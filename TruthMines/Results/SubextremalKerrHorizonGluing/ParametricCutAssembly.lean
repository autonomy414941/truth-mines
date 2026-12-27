module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ReservoirAssembly

/-!
# Intrinsic Sobolev representations of the localized chart amplitudes

The local scalar data are cut off in one regular chart and extended
as actual global sphere functions. The other chart uses the same
Sobolev vector; on overlap its value is the native stereo pullback.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Bool} {s : ℕ} {f g : Data X}

lemma CutRep.mul (hf : CutRep b s f) (hg : CutRep b s g) :
    CutRep b s (fun x p=>f x p*g x p) := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  refine ⟨_,
    ((sphereMulCLM (s+5) (by omega)).contDiff.comp hU).clm_apply hV,?_⟩
  filter_upwards [hu,hv] with x hx hy p hp
  simp only [Function.comp_apply]
  rw [eval_apply,evalChartH_sphereMulCLM,← eval_apply,← eval_apply,hx p hp,hy p hp]

lemma CutRep.pow (hf : CutRep b s f) (n : ℕ) :
    CutRep b s (fun x p=>f x p^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (CutRep.const (X:=X) (b:=b) (s:=s) 1)
  | succ n ih =>
    simpa only [pow_succ] using ih.mul hf

theorem CutRep.join {f : Bool→Data X} (h : ∀ b,CutRep b s (f b))
    (hc : ∀ᶠ x in 𝓝 0, Disk.Compatible (fun b=>f b x)) :
    ∃ U : X→H s, ContDiff ℝ ∞ U ∧
      ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→eval (by omega) b p (U x)=f b x p := by
  choose U hU he using h
  let V (x : X) := Disk.join (s+5) (fun b=>U b x)
  have hV : ContDiff ℝ ∞ V := (Disk.join (s+5)).contDiff.comp
    (contDiff_pi.mpr hU)
  refine ⟨V,hV,?_⟩
  filter_upwards [he false,he true,hc] with x h₀ h₁ ht b p hp
  exact Disk.eval_join (by omega) (fun b=>U b x) (fun c=>by cases c <;> assumption) ht b p hp

/-- A local scalar cutoff represents a global sphere function with
the correct chart transition and exactly vanishing opposite pole. -/
theorem CutRep.compact {χ : Pt2→ℝ} (hf : CutRep b s f)
    (hχ : ContDiff ℝ smoothOrder χ) (hzero : ∀ p,7/2≤normSq2 p→χ p=0) :
    ∃ U : X→H s,ContDiff ℝ ∞ U ∧
      (∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→eval (by omega) b p (U x)=χ p*f x p) ∧
      (∀ x p,7/2≤normSq2 p→eval (by omega) b p (U x)=0) ∧
      (∀ x p,normSq2 p<2/7→eval (by omega) (!b) p (U x)=0) := by
  obtain ⟨V,hV,hv⟩ := hf
  let h := Disk.extend b hχ
  let U (x : X) := mulSmoothCLM h (s+5) (V x)
  have hU : ContDiff ℝ ∞ U := (mulSmoothCLM h (s+5)).contDiff.comp hV
  refine ⟨U,hU,?_,?_,?_⟩
  · filter_upwards [hv] with x hx p hp
    rw [eval_apply,show U x=mulSmoothCLM h (s+5) (V x) from rfl,
      evalChartH_mulSmoothCLM,Disk.extend_same b hχ hp,← eval_apply,hx p hp]
  · intro x p hp
    have hz : h.chart b p=0 := by simp [h,Disk.extend,hzero p hp]
    rw [eval_apply,show U x=mulSmoothCLM h (s+5) (V x) from rfl,
      evalChartH_mulSmoothCLM,hz,zero_mul]
  · intro x p hp
    have hz : h.chart (!b) p=0 := by
      have hn : (!b)≠b := by cases b <;> decide
      simp only [h,Disk.extend,hn,ite_false,Disk.other]
      split
      · rfl
      · rename_i hp₀
        have hp' : 0<normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp₀)
        have he : 7/2≤normSq2 (stereoTransition2 p) := by
          rw [normSq2_stereoTransition2 hp₀,le_div_iff₀ hp']
          linarith
        rw [hzero _ he,mul_zero]
    rw [eval_apply,show U x=mulSmoothCLM h (s+5) (V x) from rfl,
      evalChartH_mulSmoothCLM,hz,zero_mul]

end TruthMines.SubextremalKerrHorizonGluing.Collar
