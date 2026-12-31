module

public import TruthMines.Results.HyperDeck.Degree
public import TruthMines.Results.HyperDeck.Ellipse
public import TruthMines.Results.HyperDeck.Laurent

/-!
# Symmetrization into polynomials of the gap length
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment Finset Real

variable {m N : ℕ} {a B : ℝ} {u : ℂ}

/-- Twice the Chebyshev polynomial evaluated at half the argument. -/
def wave : ℕ → ℂ → ℂ
  | 0, _ => 2
  | 1, x => x
  | j+2, x => x*wave (j+1) x - wave j x

lemma wave_low {f : Signal} (hf : Low 1 f) (j : ℕ) :
    Low j (fun I => wave j (f I)) := by
  induction j using Nat.twoStepInduction with
  | zero => exact Low.const _
  | one => exact hf
  | more j h₁ h₂ =>
    have hh := hf.mul h₂
    rw [show 1+(j+1) = j+2 by omega] at hh
    exact hh.sub (h₁.widen (by omega))

lemma wave_eval (hu : u ≠ 0) (j : ℕ) :
    wave j (u+u⁻¹) = u^j + (u⁻¹)^j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [wave]
  | one => simp [wave]
  | more j h₁ h₂ =>
    rw [wave,h₁,h₂,pow_succ _ (j+1),pow_succ _ (j+1)]
    simp only [pow_succ]
    field_simp
    ring

def approx (K : ℕ) (c e : ℕ → ℂ) (x : ℂ) :=
  (1/2:ℂ)*((∑ i ∈ range K, c i * wave i x) - ∑ i ∈ range K, e i * wave (i+1) x)

lemma approx_low {f : Signal} (hf : Low 1 f) (K : ℕ) (c e : ℕ → ℂ) :
    Low K (fun I => approx K c e (f I)) := by
  apply Low.scale
  apply Low.sub
  · exact Low.sum _ fun i hi => Low.scale (c i) ((wave_low hf i).widen (mem_range.mp hi).le)
  exact Low.sum _ fun i hi => Low.scale (e i) ((wave_low hf (i+1)).widen (mem_range.mp hi))

lemma to_circle (hN : 0 < N) (hm : m ≤ N) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u+u⁻¹ = (4:ℂ)/N*m-2 := by
  let x := 2*(m:ℝ)/N-1
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h₁ : -1 ≤ x := by unfold x; linarith [show 0 ≤ 2*(m:ℝ)/N by positivity]
  have h₂ : x ≤ 1 := by
    have hh : 2*(m:ℝ)/N ≤ 2 := (div_le_iff₀ hn).mpr (by gcongr)
    unfold x
    linarith
  refine ⟨_,Complex.norm_exp_ofReal_mul_I (arccos x),?_⟩
  rw [← Complex.exp_neg,← neg_mul]
  have hh := Complex.ofReal_cos (arccos x)
  rw [Complex.cos,cos_arccos h₁ h₂] at hh
  unfold x at hh
  push_cast at hh
  linear_combination -2 * hh

lemma symmetrize {f : ℂ → ℂ} (hf : Smooth f) (hs : ∀ u, f u⁻¹ = f u)
    (ha : 0 < a) (ha' : a < 1) (hb : ∀ w, ‖w‖ = a ∨ ‖w‖ = a⁻¹ → ‖f w‖ ≤ B) (K : ℕ) :
    ∃ c e, ∀ u : ℂ, ‖u‖ = 1 →
      ‖f u - approx K c e (u+u⁻¹)‖ ≤ 2*(B*a^K/(1-a)) := by
  obtain ⟨c,e,hh⟩ := series K hf ha ha' hb
  refine ⟨c,e,fun u hu => ?_⟩
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have ht := norm_add_le_of_le (hh u hu) (hh u⁻¹ (by rw [norm_inv,hu,inv_one]))
  rw [hs,inv_inv] at ht
  let G (u : ℂ) := (∑ i ∈ range K, u^i*c i) - ∑ i ∈ range K, (u⁻¹)^(i+1)*e i
  have he : f u - approx K c e (u+u⁻¹) = (1/2:ℂ)*((f u-G u) + (f u-G u⁻¹)) := by
    simp only [approx,wave_eval hn,mul_add,add_mul,sum_add_distrib,G,inv_inv,mul_comm (c _),mul_comm (e _)]
    ring
  rw [he,norm_mul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  unfold G
  rw [inv_inv]
  linarith only [ht]

end

end TruthMines.Results.HyperDeck
