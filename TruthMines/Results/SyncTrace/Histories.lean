module

public import TruthMines.Results.SyncTrace.Lift

/-!
# Reconstruction of weighted histories from the concatenation
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}

def growth (H : ℝ) (n R : ℕ) := 2*4^R*gain H n (R+1)^(R+2)

lemma growth_low (hH : 2 ≤ H) (n R : ℕ) : 1 ≤ growth H n R :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (gain_low hH _ _))

lemma growth_step (hH : 2 ≤ H) (n : ℕ) (hr : r ≤ R) :
    2*(4^r*growth H n R^r*gain H n (R+1)^(r+1+1)) ≤ growth H n R^(r+1) := by
  have hh := growth_low hH n R
  have hg := gain_low hH n (R+1)
  rw [pow_succ (growth H n R) r]
  calc
    _ ≤ 2*(4^R*growth H n R^r*gain H n (R+1)^(R+2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity))
        (pow_le_pow_right₀ hg (by omega)) (by positivity) (by positivity)) (by norm_num)
    _ = _ := by unfold growth; ring

lemma Regular.history (hC : Regular C H n) (hm : Margin H δ)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hδ : (↑R+1)*t ≤ δ)
    (hv : Disk a t 1 v) (hf : State a t r f) (hr : r ≤ R) :
    ∃ g, Shape (2*H*δ) (r+1) (growth H n R^r) g ∧
      ∀ x, cm (reads C x) g = weighted v f x := by
  have hY := growth_low hm.large n R
  induction hf with
  | @scalar r c hc =>
    have hv' := Wedge.of_disk hv ha (le_trans
      (by gcongr; push_cast; simp : (↑(1:ℕ):ℝ)*t ≤ (↑R+1)*t) hδ)
    obtain ⟨g,hg,hg'⟩ := hC.base hm hv' hc r
    exact ⟨g,hg.increase (one_le_pow₀ hY),hg'⟩
  | @mix r f g α β _ _ hab ih₁ ih₂ =>
    obtain ⟨U,hu,hu'⟩ := ih₁ hr
    obtain ⟨V,hv₁,hv₂⟩ := ih₂ hr
    refine ⟨fun x => α*U x + β*V x,hu.mix hv₁ ?_,fun x => ?_⟩
    · rw [← add_mul]
      exact mul_le_of_le_one_left (by positivity) hab
    rw [cm_add,cm_mul,cm_mul,hu',hv₂]
    unfold weighted
    ring
  | @step r f q hq h0 hs ih =>
    have hw := Wedge.of_disk (hv.mul hq ha ht) ha (le_trans
      (by gcongr; exact_mod_cast (show 1+(r+1) ≤ R+1 by omega) :
        (↑(1+(r+1):ℕ):ℝ)*t ≤ (↑R+1)*t) hδ)
    have hl := Nat.le_of_succ_le hr
    choose U hu hu' using fun b => ih b hl
    let G (j : Sym) (y : Bits) := (v*4^r)*U j y
    have hg (j : Sym) : Shape (2*H*δ) (r+1) (4^r*growth H n R^r) (G j) := by
      apply (hu j).scale
      rw [norm_mul,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) (hv.unit ha)) (by positivity)
    have he (b : Sym) (x : Bits) : weighted v f (x++[b]) =
        (v*q)*weighted v f x + cm (reads C x) (G b) := by
      unfold G
      rw [cm_mul,hu']
      simp only [weighted,List.length_append,List.length_singleton,pow_succ]
      field_simp
      ring
    obtain ⟨g,hg,hg'⟩ := hC.lift hm hw (Nat.succ_le_succ hl) hg (by simp [weighted,h0]) he
    exact ⟨g,hg.increase (growth_step hm.large n hl),hg'⟩

lemma Regular.total {U : Mark} (hC : Regular C H n) (hm : Margin H δ)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hδ : (↑R+1)*t ≤ δ)
    (hv : Disk a t 1 v) (hf : Live a t r U) (hr : r ≤ R) :
    ∃ g, Shape (2*H*δ) (r+2) (growth H n R^(r+1)) g ∧
      ∀ x, cm (reads C x) g = totalMark v U x := by
  choose G hg hg' using fun b => hC.history hm ht ha hδ hv (hf b) hr
  have he (b : Sym) (x : Bits) : totalMark v U (x++[b]) =
      1*totalMark v U x + cm (reads C x) (G b) := by rw [total_append,hg',one_mul,one_mul]
  have hg₁ (b : Sym) := (hg b).increase
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (growth_low hm.large n R)) r)
      (one_le_pow₀ (n := r) (show (1:ℝ) ≤ 4 by norm_num)))
  obtain ⟨g,hg,hg'⟩ := hC.lift hm (Wedge.one δ) (Nat.succ_le_succ hr) hg₁
    (by simp [totalMark]) he
  exact ⟨g,hg.increase (growth_step hm.large n hr),hg'⟩

end

end TruthMines.Results.SyncTrace
