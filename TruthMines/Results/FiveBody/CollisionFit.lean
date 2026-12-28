module

public import TruthMines.Results.FiveBody.PairControl

/-!
# Fitting guard states into fixed windows
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B U D K R : ℝ} {q u : Config ι} {i j : ι}

def relCap (ι : Type*) [Fintype ι] (p : PairMass) (d B U D : ℝ) :=
  (pairedEnergy ι p d B U * (2*D) + p.a*p.b)/(p.μ/2)

structure Fit (hm : ∀ i, 0 < m i) (d B U D K : ℝ) : Prop where
  size : 1 ≤ K
  pos : D ≤ K
  diam : 2*D ≤ K
  vel : U ≤ K
  energy : ∀ i j, pairedEnergy ι (massesAt hm i j) d B U ≤ K
  rel : ∀ i j, relCap ι (massesAt hm i j) d B U D ≤ K
  product : ∀ i j, (massesAt hm i j).μ * (relCap ι (massesAt hm i j) d B U D + 2*D) ≤ K

theorem fit_exists (hm : ∀ i, 0 < m i) (d B U D : ℝ) : ∃ K, Fit hm d B U D K := by
  have he : ∀ᶠ K : ℝ in atTop, ∀ i j, pairedEnergy ι (massesAt hm i j) d B U ≤ K :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hr : ∀ᶠ K : ℝ in atTop, ∀ i j, relCap ι (massesAt hm i j) d B U D ≤ K :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hp : ∀ᶠ K : ℝ in atTop, ∀ i j,
      (massesAt hm i j).μ * (relCap ι (massesAt hm i j) d B U D + 2*D) ≤ K :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  suffices ∀ᶠ K in atTop, Fit hm d B U D K from this.exists
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop D,eventually_ge_atTop (2*D),
    eventually_ge_atTop U,he,hr,hp] with K h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

lemma positions_separation (hD : ‖q‖ ≤ D) (i j : ι) : ‖q j-q i‖ ≤ 2*D :=
  (norm_sub_le _ _).trans ((add_le_add ((norm_le_pi_norm q j).trans hD)
    ((norm_le_pi_norm q i).trans hD)).trans_eq (two_mul D).symm)

lemma Guard.fits (h : Guard hm d B q u) (hu : SpeedCap m B U) (hD : ‖q‖ ≤ D)
    (hf : Fit hm d B U D K) (hij : i ≠ j) (hr : ‖q j-q i‖ ≤ R)
    (hc : ‖q j-q i‖ ≤ d ∨ (Alone d q i ∧ Alone d q j)) :
    let p := massesAt hm i j
    ‖p.combine (q i,u i) (q j,u j)‖ ≤ K ∧
    p.relative (q i,u i) (q j,u j) ∈ pairWindow p K R ∧
    ‖u j-u i‖^2 * ‖q j-q i‖ ≤ K^2 := by
  let p := massesAt hm i j
  have hp := p.μ_pos
  obtain ⟨h₁,h₂⟩ := h.controlled hu hij hc
  have hd := positions_separation hD i j
  have hx := norm_pos_iff.mpr (sub_ne_zero.mpr (h.free.ne hij.symm))
  have hs : ‖u j-u i‖^2 * ‖q j-q i‖ ≤ relCap ι p d B U D := p.relative_bound hx hd h₂
  refine ⟨?_,⟨hr,?_,?_⟩,hs.trans ((hf.rel i j).trans (by nlinarith [hf.size]))⟩
  · rw [Prod.norm_def]
    exact max_le ((p.center_norm ((norm_le_pi_norm q i).trans hD)
      ((norm_le_pi_norm q j).trans hD)).trans hf.pos) (h₁.trans hf.vel)
  · change ‖q j-q i‖ * ‖p.μ • (u j-u i)‖ ≤ K
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_left_comm]
    apply le_trans _ (hf.product i j)
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hh : ‖u j-u i‖ ≤ ‖u j-u i‖^2+1 := by nlinarith [sq_nonneg (‖u j-u i‖-1)]
    linarith only [mul_le_mul_of_nonneg_right hh hx.le,hs,hd]
  · rw [PairMass.relative_energy]
    exact h₂.trans (hf.energy i j)

end TruthMines.FiveBody
