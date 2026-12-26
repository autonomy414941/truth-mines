module

public import TruthMines.Results.ErnstFiberRigidity.Inverse
public import TruthMines.Results.StationaryPrehorizonClosure.Differentiated
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # The conormal space has spatial dimension at most one -/

variable {p : Vec4} {S : Set Vec4} {f w : Vec4 → ℝ}

/-- The stationary time, two equations, and one free spatial coordinate. -/
def straighten (f w : Vec4 → ℝ) (k : Jx) (q : Vec4) :=
  mkVec4 (q 0) (f q) (w q) (q k.succ)

lemma straighten_smooth (hf : ContDiffAt ℝ ∞ f p) (hw : ContDiffAt ℝ ∞ w p)
    (k : Jx) : ContDiffAt ℝ ∞ (straighten f w k) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [straighten, mkVec4] <;> first | exact hf | exact hw | fun_prop

lemma eval_partial_pair (v : Vec4) (i j k : Jx)
    (hd : i ≠ j) (he : k ≠ i ∧ k ≠ j)
    (hv : v 0 = 0) (hk : v k.succ = 0) (f : Vec4 → ℝ) (p : Vec4) :
    fderiv ℝ f p v = v i.succ * part i f p + v j.succ * part j f p := by
  have ha : ∀ l : Jx, l = i ∨ l = j ∨ l = k := by
    exact (show ∀ i j k : Jx, i ≠ j → k ≠ i ∧ k ≠ j →
      ∀ l, l = i ∨ l = j ∨ l = k by decide) i j k hd he
  have hc : v = v i.succ • basisVec4 i.succ + v j.succ • basisVec4 j.succ := by
    ext m
    cases m using Fin.cases with
    | zero => simp [hv, basisVec4, Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j)]
    | succ l =>
      rcases ha l with rfl | rfl | rfl
      · simp [basisVec4, hd]
      · simp [basisVec4, hd.symm]
      · simp [hk, basisVec4, he]
  conv_lhs => rw [hc]
  rw [map_add, map_smul, map_smul]
  rfl

lemma straighten_injective (hf : ContDiffAt ℝ ∞ f p) (hw : ContDiffAt ℝ ∞ w p)
    (i j k : Jx) (hd : i ≠ j) (he : k ≠ i ∧ k ≠ j)
    (hm : part i f p * part j w p ≠ part j f p * part i w p) :
    Function.Injective (fderiv ℝ (straighten f w k) p) := by
  let F := straighten f w k
  have hF := (straighten_smooth hf hw k).differentiableAt (by simp)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hz (l : Fin 4) : fderiv ℝ (fun q => F q l) p v = 0 := by
    rw [fderiv_apply hF]
    exact congrFun hv l
  have hc (l : Fin 4) :
      fderiv ℝ (fun q : Vec4 => q l) p v = v l := by
    rw [(hasFDerivAt_apply l p).fderiv]
    rfl
  have h0 : v 0 = 0 := (hc 0).symm.trans (hz 0)
  have hk : v k.succ = 0 := (hc k.succ).symm.trans (hz 3)
  have hu : fderiv ℝ f p v = 0 := hz 1
  have ht : fderiv ℝ w p v = 0 := hz 2
  rw [eval_partial_pair v i j k hd he h0 hk] at hu ht
  have hi : v i.succ = 0 := by
    apply (mul_eq_zero.mp (show (part i f p * part j w p - part j f p * part i w p) *
      v i.succ = 0 by linear_combination part j w p * hu - part j f p * ht)).resolve_left
    exact sub_ne_zero.mpr hm
  have hj : v j.succ = 0 := by
    apply (mul_eq_zero.mp (show (part i f p * part j w p - part j f p * part i w p) *
      v j.succ = 0 by linear_combination part i f p * ht - part i w p * hu)).resolve_left
    exact sub_ne_zero.mpr hm
  have ha : ∀ l : Jx, l = i ∨ l = j ∨ l = k := by
    exact (show ∀ i j k : Jx, i ≠ j → k ≠ i ∧ k ≠ j →
      ∀ l, l = i ∨ l = j ∨ l = k by decide) i j k hd he
  ext m
  cases m using Fin.cases with
  | zero => exact h0
  | succ l =>
    rcases ha l with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk

lemma residual_minor {t : ℝ} (ht : ∀ q ∈ S, q 0 = t) (hp : p ∈ residual S)
    (hf : Vanishes S p f) (hw : Vanishes S p w) (i j : Jx) :
    part i f p * part j w p = part j f p * part i w p := by
  by_cases hd : i = j
  · rw [hd]
  have hh : ∀ i j : Jx, ∃ k : Jx, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, he⟩ := hh i j
  by_contra hm
  apply no_straightening (F := straighten f w k) (r := fun q => q k.succ)
    (γ := fun x => mkVec4 t 0 0 x) hp
  · exact (hf.sm.and hw.sm).mono (fun _ h => straighten_smooth h.1 h.2 k)
  · exact straighten_injective hf.sm.self_of_nhds hw.sm.self_of_nhds i j k hd he hm
  · exact (continuous_apply _).continuousAt
  · apply contDiff_pi.mpr
    intro l
    fin_cases l <;> simp [mkVec4] <;> fun_prop
  · filter_upwards [hf.zero, hw.zero] with q h₁ h₂ hq
    unfold straighten
    rw [ht q hq.1, h₁ hq, h₂ hq]

theorem residual_cross {t : ℝ} (ht : ∀ q ∈ S, q 0 = t) (hp : p ∈ residual S)
    (hf : Vanishes S p f) (hw : Vanishes S p w) (L : Rows) (j : Jx) :
    act L f p * part j w p = part j f p * act L w p := by
  unfold act dot
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, residual_minor ht hp hf hw i j]
  ring

end TruthMines.Results.ErnstFiberRigidity
end
