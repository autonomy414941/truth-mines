/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.FixedUVStability
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Hypothesis U with a fixed matched endpoint

Specialization of the previously verified matched-endpoint cone
contraction to the source's actual marginal recursion and irrelevant
difference inequality. The two-trajectory Lipschitz estimates are
explicit hypotheses; one-trajectory bounds do not imply them.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open TruthMines.Results.YangMills4DMassGap.FixedUV
open Filter
open scoped Topology

variable {K : Type*} [NormedAddCommGroup K]

/-- A sufficiently large floor for the actual marginal coupling. -/
theorem exists_matchedCoupling_floor {C θ μ : ℝ} (hC : 0≤C)
    (hθ : 0<θ) (hθμ : θ<μ) (hμ : μ<1) :
    ∃ floor a : ℝ, 0<floor ∧ 0<a ∧ θ+(C/floor^2)*a≤μ ∧
      θ+(C/floor^2)*a < 1-C/floor^2-C/a := by
  let a := 2*C/(1-μ)+1
  have hμ1 : 0<1-μ := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  let δ := min ((1-μ)/4) ((μ-θ)/(2*a))
  have hδ : 0<δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  let floor := Real.sqrt (C/δ)+1
  have hf : 0<floor := by dsimp [floor]; positivity
  have hδ' : C/floor^2≤δ := by
    apply (div_le_iff₀ (sq_pos_of_pos hf)).2
    have hx := Real.sq_sqrt (div_nonneg hC hδ.le)
    have he : C≤δ*(Real.sqrt (C/δ))^2 := by rw [hx,mul_div_cancel₀ _ hδ.ne']
    exact he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [floor]; linarith) 2) hδ.le)
  have hhalf : C/a≤(1-μ)/2 := by
    apply (div_le_iff₀ ha).2
    unfold a
    rw [mul_add,show (1-μ)/2*(2*C/(1-μ))=C by field_simp]
    linarith
  have hδa : δ*a ≤ (μ-θ)/2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right ((1-μ)/4) ((μ-θ)/(2*a))) ha.le
    change δ*a≤_
    convert h using 1
    field_simp
  refine ⟨floor,a,hf,ha,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hδ' ha.le]
  · have hδ0 : δ≤(1-μ)/4 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hδ' ha.le]

/-- The actual pair of source RG trajectories. Both bare recursions are
literal equations; Δg and ΔK inequalities compare distinct trajectories. -/
theorem matched_uv_hypothesisU {C θ μ : ℝ} (hC : 0≤C)
    (hθ : 0<θ) (hθμ : θ<μ) (hμ : μ<1) :
    ∃ floor>0, ∀ {h m : ℕ}, h≤m →
      ∀ (b₁ b₂ g₁ g₂ : ℕ → ℝ) (K₁ K₂ : ℕ → K) (c₀ : ℝ),
      (∀ j, h≤j → j≤m → floor≤b₁ j) →
      (∀ j, h≤j → j<m → b₁ j=b₁ (j+1)-c₀+g₁ (j+1)) →
      (∀ j, h≤j → j<m → b₂ j=b₂ (j+1)-c₀+g₂ (j+1)) →
      (∀ j, h≤j → j<m → |g₁ (j+1)-g₂ (j+1)|≤C*(|b₁ (j+1)-b₂ (j+1)|/(b₁ (j+1))^2+
        ‖K₁ (j+1)-K₂ (j+1)‖)) →
      (∀ j, h≤j → j<m → ‖K₁ j-K₂ j‖≤θ*‖K₁ (j+1)-K₂ (j+1)‖+
        C*|b₁ (j+1)-b₂ (j+1)|/(b₁ (j+1))^2) →
      b₁ h=b₂ h → ‖K₁ h-K₂ h‖≤μ^(m-h)*‖K₁ m-K₂ m‖ := by
  obtain ⟨floor,a,hfloor,ha,hμs,hsep⟩ := exists_matchedCoupling_floor hC hθ hθμ hμ
  let δ := C/floor^2
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hδ1 : 0<1-δ := by linarith [div_nonneg hC ha.le,mul_nonneg hδ ha.le]
  refine ⟨floor,hfloor,?_⟩
  intro h m hhm b₁ b₂ g₁ g₂ K₁ K₂ c₀ hb hg₁ hg₂ hg hK hmatch
  let D := fun j=>|b₁ j-b₂ j|
  let U := fun j=>‖K₁ j-K₂ j‖
  have hD j : 0≤D j := abs_nonneg _
  have hU j : 0≤U j := norm_nonneg _
  have hmaj (j : ℕ) (hh : h≤j) (hm : j≤m) :
      C*D j/(b₁ j)^2 ≤ δ*D j := by
    have hsq := pow_le_pow_left₀ hfloor.le (hb j hh hm) 2
    exact (div_le_div_of_nonneg_left (mul_nonneg hC (hD j)) (sq_pos_of_pos hfloor) hsq).trans_eq (by dsimp [δ]; ring)
  have hd (j : ℕ) (hh : h≤j) (hj : j<m) :
      (1-δ)*D (j+1)-C*U (j+1)≤D j := by
    have he : b₁ (j+1)-b₂ (j+1) = (b₁ j-b₂ j)-(g₁ (j+1)-g₂ (j+1)) := by
      linarith [hg₁ j hh hj,hg₂ j hh hj]
    have ht : |(b₁ j-b₂ j)-(g₁ (j+1)-g₂ (j+1))| ≤ |b₁ j-b₂ j|+|g₁ (j+1)-g₂ (j+1)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (b₁ j-b₂ j) (-(g₁ (j+1)-g₂ (j+1)))
    rw [← he] at ht
    change D (j+1)≤D j+|g₁ (j+1)-g₂ (j+1)| at ht
    have hg' := hg j hh hj
    change |g₁ (j+1)-g₂ (j+1)|≤C*(D (j+1)/(b₁ (j+1))^2+U (j+1)) at hg'
    rw [mul_add,← mul_div_assoc] at hg'
    linarith [hmaj (j+1) (by omega) (by omega)]
  have hu (j : ℕ) (hh : h≤j) (hj : j<m) :
      U j≤δ*D (j+1)+θ*U (j+1) := by
    have h' := hK j hh hj
    change U j≤θ*U (j+1)+C*D (j+1)/(b₁ (j+1))^2 at h'
    linarith [hmaj (j+1) (by omega) (by omega)]
  have hmatch' : D h=0 := by simp [D,hmatch]
  have h := (matched_endpoint_contraction hhm D U hδ1 hC hδ hθ ha hsep
    (hμs.trans_lt hμ) (fun j _=>hD j) (fun j _=>hU j) hmatch' hd hu).2
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0≤θ+δ*a) hμs _) (hU m))

/-- Fixed matched endpoint and bounded initial irrelevant difference give
the source's strict finite-volume seed eventually, provided the actual
endpoint functional, limit and strict seed margin are established. -/
theorem matched_uv_seed_eventually {h : ℕ} {μ M : ℝ}
    (hμ : 0≤μ) (hμ1 : μ<1)
    (b₁ b₂ : ℕ → ℝ) (K₁ K₂ : ℕ → K)
    (hmatch : ∀ᶠ k in atTop, b₁ k=b₂ k)
    (hcontract : ∀ᶠ k in atTop, ‖K₁ k-K₂ k‖≤M*μ^(k-h))
    (base : ℝ×K) (hbase : Tendsto (fun k=>(b₁ k,K₁ k)) atTop (𝓝 base))
    (F : ℝ×K → ℝ) (hF : Continuous F) (hseed : F base<19/10000) :
    Tendsto (fun k=>F (b₂ k,K₂ k)) atTop (𝓝 (F base)) ∧
      ∀ᶠ k in atTop, F (b₂ k,K₂ k)≤19/10000 := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hμ hμ1).comp
    (tendsto_sub_atTop_nat h)).const_mul M
  have hd : Tendsto (fun k=>dist (b₁ k,K₁ k) (b₂ k,K₂ k)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) ?_
      (by simpa only [mul_zero,Function.comp_apply] using ht)
    filter_upwards [hmatch,hcontract] with k hk hu
    simpa [Prod.dist_eq,hk,dist_eq_norm] using hu
  have h := (hF.tendsto base).comp (hbase.congr_dist hd)
  exact ⟨h,h.eventually (eventually_le_nhds hseed)⟩

end TruthMines.Results.YangMills4DMassGap.Stage2
