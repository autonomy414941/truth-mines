module

public import TruthMines.Results.NullFaceAttachment.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Homogeneity of the optical quantities and connection identities -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Optical Chart

variable {g : Optical} {r C H : ℝ} {p : Event}

/-- Keep metric components unchanged under the new unit of length.
The connection coefficients have weight one. -/
def zoom (g : Optical) (r : ℝ) : Optical where
  a p := g.a (r • p)
  b p := g.b (r • p)
  γ p := g.γ (r • p)
  Γ p := r • g.Γ (r • p)

namespace zoom

lemma metric_eq (g : Optical) (r : ℝ) (p V W : Event) :
    (zoom g r).metric p V W = g.metric (r • p) V W := rfl

lemma christ (g : Optical) (r : ℝ) (p V W : Event) :
    (zoom g r).Γ p V W = r • g.Γ (r • p) V W := rfl

lemma L_eq (g : Optical) (r : ℝ) (p : Event) : (zoom g r).L p = g.L (r • p) := rfl

lemma Q_eq (g : Optical) (r : ℝ) (p : Event) (x y : Plane) :
    (zoom g r).Q p x y = r*g.Q (r • p) x y := rfl

lemma size_eq (hr : 0 < r) (g : Optical) (p : Event) :
    (zoom g r).size p = r*g.size (r • p) := by
  simp only [size,Q_eq,abs_mul,abs_of_pos hr,mul_add]

lemma expansion_eq (g : Optical) (r : ℝ) :
    (zoom g r).expansion = r • (fun p => g.expansion (r • p)) := by
  funext p
  simp only [Pi.smul_apply,smul_eq_mul,expansion,Q_eq,
    show (zoom g r).γ p = g.γ (r • p) from rfl]
  ring

lemma smooth_metric (hp : g.RegularAt p) (X Z : Event) :
    ContDiffAt ℝ ∞ (fun q => g.metric q X Z) p := by
  have hs (W : Event) : ContDiffAt ℝ ∞ (fun q => g.screen q W) p :=
    contDiffAt_const.sub (hp.shift.const_smul W.1)
  exact ((contDiffAt_const.mul hp.lapse).mul contDiffAt_const).add
    ((hp.gamma.clm_apply (hs X)).clm_apply (hs Z))

lemma dg_eq (hp : g.RegularAt (r • p)) (X Y Z : Event) :
    (zoom g r).dg p X Y Z = r*g.dg (r • p) X Y Z := by
  have h := scale_deriv ((smooth_metric hp Y Z).differentiableAt (by simp))
  exact DFunLike.congr_fun h X

lemma metric_smul (g : Optical) (p V W : Event) (r : ℝ) :
    g.metric p (r • V) W = r*g.metric p V W := by
  have he : g.screen p (r • V) = r • g.screen p V := by
    simp [screen,smul_sub,mul_smul]
  rw [metric,he,map_smul,smul_apply,smul_eq_mul,metric]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma regular (hp : g.RegularAt (r • p)) : (zoom g r).RegularAt p := by
  have hs := scale_smooth r p
  refine ⟨hp.lapse.comp p hs,hp.shift.comp p hs,hp.gamma.comp p hs,
    (hp.christ.comp p hs).const_smul r,hp.symm,?_,?_⟩
  · intro X Y
    rw [christ,christ,hp.torsion]
  · intro X Y Z
    rw [metric_eq,christ,metric_smul,dg_eq hp,dg_eq hp,dg_eq hp]
    linarith only [congrArg (fun a : ℝ => r*a) (hp.koszul X Y Z)]

lemma null (hp : g.RegularAt (r • p)) (hn : g.NullAt (r • p)) : (zoom g r).NullAt p := by
  constructor
  · intro X
    rw [christ,L_eq,Prod.smul_snd,Prod.smul_snd,hn.alongL,smul_zero]
  · intro X
    rw [christ,Prod.smul_fst,hn.alongU,smul_zero]
  · rw [christ,L_eq,Prod.smul_fst,smul_eq_mul]
    change g.a _ * _ = fderiv ℝ (fun q => g.a (r • q)) p _
    rw [scale_deriv (hp.lapse.differentiableAt (by simp)),smul_apply,smul_eq_mul,
      ← hn.lapse]
    ring
  · rw [christ,Prod.smul_snd,Prod.smul_snd,smul_eq_mul,mul_smul,← hn.pregeodesic]

end zoom

end TruthMines.Results.NullFaceAttachment
