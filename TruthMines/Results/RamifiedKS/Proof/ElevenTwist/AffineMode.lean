module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Reconstruct

/-!
# The two independent normal variations

The upper component of the right side is fixed. The lower one is
a single affine function evaluated on every one of the annuli.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

abbrev Params := ℂ × ℂ

variable {ι : Type}

def affine (b : Params) (t : ℂ) := b.1 + b.2*t

def motion (a r : ℂ) : Params →L[ℂ] A where
  toFun b := (b.1+b.2*a) • (1:A) + b.2 • (r • Z)
  map_add' x y := by
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [add_mul,add_add_add_comm x.1,add_smul,add_smul x.2]
    abel
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,
      smul_add,smul_smul,mul_add,mul_assoc]
  cont := by fun_prop

theorem motion_val (a r : ℂ) (b : Params) (z : D) :
    (motion a r b).val z = affine b (a+r*z.val) := by
  change (b.1+b.2*a)*1 + b.2*(r*z.val) = _
  unfold affine
  ring

def seed (c : ι → ℂ) (r : ℂ) : Params →L[ℂ] Loops ι :=
  ContinuousLinearMap.pi fun i => inc.comp (motion (c i) r)

def prescribed (c : ι → ℂ) (r : ℂ) (b : Params) :=
  (vector (ι:=ι) r,seed c r b)

theorem seed_regular (c : ι → ℂ) (r : ℂ) (b : Params) (i : ι) :
    regular (seed c r b i) = motion (c i) r b := reg_inc _

theorem seed_polar (c : ι → ℂ) (r : ℂ) (b : Params) (i : ι) :
    polar (seed c r b i) = 0 := pol_inc _

theorem seed_val (c : ι → ℂ) (r : ℂ) (b : Params) (i : ι) (k : Band) :
    ev L k (seed c r b i) = affine b (boundary c r i k) := motion_val _ _ _ _

theorem prescribed_zero (c : ι → ℂ) (r : ℂ) : prescribed c r 0 = (vector r,0) := by
  simp [prescribed]

variable [Fintype ι]

theorem prescribed_analytic (c : ι → ℂ) (r : ℂ) : AnalyticAt ℂ (prescribed c r) 0 :=
  analyticAt_const.prod ((seed c r).analyticAt _)

theorem prescribed_derivative (c : ι → ℂ) (r : ℂ) (v : Params) :
    fderiv ℂ (prescribed c r) 0 v = (0,seed c r v) := by
  have h := (hasFDerivAt_const (𝕜:=ℂ) (x:=(0:Params)) (vector (ι:=ι) r)).prodMk
    ((seed c r).hasFDerivAt (x:=0))
  rw [show prescribed c r = (fun b => (vector r,seed c r b)) from rfl,h.fderiv]
  rfl

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
