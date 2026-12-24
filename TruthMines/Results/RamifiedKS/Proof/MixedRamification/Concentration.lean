module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Recentering
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.GaussianLimit
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaEvaluation

/-!
# Concentration of normalized evaluation at the maximizing centre
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

theorem factor_inverse (n : ℕ) (a b : V) : factor H n a b * factor H n b a = 1 := by
  rw [factor,factor,← exp_add,phase_swap H a b]
  simp

theorem recover_value {n m : ℕ} (hn : 0 < n) (a b : V) (φ : Module.Dual ℂ (V → ℂ)) :
    factor H n b a * conj (recenter H (n+m) a (profile H (n+m) φ) (mix n m b a - a)) /
        gauge H (n+m) (mix n m b a - a) =
      φ (peak H (n+m) (mix n m b a)) := by
  have e : factor H (n+m) (mix n m b a - a) a = factor H n b a := by
    rw [factor_sub,factor_mix H hn]
    simp [factor]
  have hg (x : V) : conj (gauge H (n+m) x) = gauge H (n+m) x := by
    rw [gauge,← Complex.exp_conj,map_mul,map_natCast,conj_ofReal]
  rw [recenter,e,add_sub_cancel,profile,map_mul,map_mul,hg,factor_conj,conj_conj]
  apply (div_eq_iff (gauge_ne H _ _)).mpr
  rw [← mul_assoc,mul_left_comm (factor H n b a),factor_inverse,mul_one,mul_comm]

variable {I : Type} {P : I → V → ℂ} {p : Graph.Points I} {n : ℕ}
variable {r : ℕ → ℕ} {u : ℕ → V} {a : V} {φ : ℕ → Module.Dual ℂ (V → ℂ)}
variable [FiniteDimensional ℂ V] [DiscreteTopology L] {H}

theorem centre_limit (hn : 0 < n) (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (hw : ∀ i, Witness H n (r i) P p (u i) (φ i)) (b : V) :
    Tendsto (fun i => φ i (peak H (n+r i) (mix n (r i) b (u i)))) atTop
      (𝓝 (factor H n b a)) := by
  let w := fun i => mix n (r i) b (u i) - u i
  let f := fun i => profile H (n+r i) (φ i)
  have h := mix_limit H hn hr hu b
  have hc := recenter_limit (f := f) (a := u) (w := w)
    (fun i => profile_section H (by omega : 0 < n+r i) (hw i).probed)
    (fun i => by simp [f,profile,(hw i).at_centre])
    (fun i x => by unfold f profile;rw [norm_conj];exact (hw i).bound x) h
  have hg : Tendsto (fun i => gauge H (n+r i) (w i)) atTop (𝓝 1) := by
    simpa only [gauge,w,ofReal_mul,ofReal_natCast,ofReal_zero,exp_zero] using h.ofReal.cexp
  have he := (((continuous_factor H n b).tendsto a).comp hu).mul
    ((Complex.continuous_conj.tendsto _).comp hc)
  have he' := he.div hg one_ne_zero
  simpa only [Pi.div_def,Function.comp_def,w,f,recover_value H hn,map_one,mul_one,div_one] using he'

theorem piece_limit (hn : 0 < n) (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (hw : ∀ i, Witness H n (r i) P p (u i) (φ i)) (b : V) (v : L) :
    Tendsto (fun i => coeff H n (r i) b (u i) v *
      φ i (peak H (n+r i) (mix n (r i) (b-v.val) (u i)))) atTop
      (𝓝 (piece H n b a v)) := by
  rw [piece,wave_eq,size_switch H a (b-v.val)]
  convert (coeff_limit H hn hr hu b v).mul (centre_limit hn hr hu hw (b-v.val)) using 2
  ring

end Theta

end

end TruthMines.MixedRamification
