module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EinsteinRicciEvaluation
import Mathlib.Tactic

/-! # Metric derivative of two horizontal gradients in the actual warped product

For circle-invariant fields the mixed Hessian entries and angular derivatives
vanish. The connection terms from differentiating the inverse area metric
cancel exactly the two horizontal Christoffel corrections. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

def hessPair (μ : ℝ) (k f u v : OrbitPlane→ℝ) (p : OrbitPlane) :=
  (scale k p)^2 * contract μ (fun i j=>orbitHess (conformalBase μ k) f i j p) (d u p) (d v p)

theorem d_pairing {μ : ℝ} (hm : μ≠0) {F : Fields} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ F.k p) {f g : OrbitPlane→ℝ}
    (df : ContDiffAt ℝ 2 f p) (dg : ContDiffAt ℝ 2 g p) (a : OrbitSlot) :
    orbitD a (pairing μ F f g) p =
      scale F.k p*(dot μ (fun b=>orbitHess (conformalBase μ F.k) f a b p) (d g p)+
        dot μ (d f p) (fun b=>orbitHess (conformalBase μ F.k) g a b p)) := by
  have da : DifferentiableAt ℝ (scale F.k) p := (hasDerivAt_scaleScalar _).differentiableAt.comp p hk
  have db := (cd_dot μ (n:=1) df dg).differentiableAt (by norm_num)
  have P := directional_mul_real (planarBasis a) (a:=scale F.k) (b:=conformalDot μ f g) da db
  change orbitD a (pairing μ F f g) p=orbitD a (scale F.k) p*conformalDot μ f g p+
    scale F.k p*orbitD a (conformalDot μ f g) p at P
  rw [P, d_scale hk,d_dot μ df dg]
  simp only [dot,dd,d,conformal_orbitHess hm hk]
  simp only [dot_forms,dot,d]
  fin_cases a <;> norm_num [flatBaseEntry] <;> field_simp [hm] <;> ring

theorem pairing_d_pairing {μ : ℝ} (hm : μ≠0) {F : Fields} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ F.k p) {f g : OrbitPlane→ℝ}
    (df : ContDiffAt ℝ 2 f p) (dg : ContDiffAt ℝ 2 g p) (z : OrbitPlane→ℝ) :
    pairing μ F z (pairing μ F f g) p =
      hessPair μ F.k f z g p+hessPair μ F.k g z f p := by
  unfold pairing hessPair
  change scale F.k p*dot μ (d z p) (d (pairing μ F f g) p) = _
  simp only [contract,dot,d,d_pairing hm hk df dg]
  ring

theorem hessPair_swap {μ : ℝ} (hm : μ≠0) {k f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ k p) (hf : ContDiffAt ℝ 2 f p) (u v : OrbitPlane→ℝ) :
    hessPair μ k f u v p=hessPair μ k f v u p := by
  have H : orbitHess (conformalBase μ k) f 1 0 p = orbitHess (conformalBase μ k) f 0 1 p := by
    rw [conformal_orbitHess hm hk,conformal_orbitHess hm hk,orbitD_comm_of_C2 hf 1 0]
    norm_num [flatBaseEntry]; ring
  unfold hessPair contract dot
  dsimp only
  rw [H]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
