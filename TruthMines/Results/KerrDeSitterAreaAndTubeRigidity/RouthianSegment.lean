module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicJacobi
import Mathlib.Tactic

/-! # The full Routhian constraint on an interpolating segment

The two positive kinetic index forms and the cosmological term are kept
separate. Equality forces the twist speed and the spatial derivative of the
log-area speed to vanish, not just the first derivative of the constraint. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

/-- One spatial derivative of the geodesic map and its time derivative. -/
structure Slice where
  V : ℝ → ℝ
  Z : ℝ → ℝ
  v : ℝ → ℝ
  z : ℝ → ℝ

def Slice.energy (Y : Slice) (u : ℝ → ℝ) := kinetic u Y.V Y.Z
def Slice.rate (Y : Slice) (u p : ℝ → ℝ) := kineticRate u p Y.V Y.Z Y.v Y.z
def Slice.index (Y : Slice) (u p q : ℝ → ℝ) := indexForm u p q Y.V Y.Z Y.v Y.z

structure Slice.Regular (Y : Slice) (u p q : ℝ→ℝ) (s : ℝ) : Prop where
  dV : HasDerivAt Y.V (Y.v s) s
  dZ : HasDerivAt Y.Z (Y.z s) s
  dv : HasDerivAt Y.v (2*wt u s*(Y.V s*(q s)^2-q s*Y.z s)) s
  dz : HasDerivAt Y.z (2*(Y.v s*q s+p s*Y.z s)) s

def constraint (Λ μ b b' : ℝ) (k u : ℝ→ℝ) (X Y : Slice) (s : ℝ) :=
  2*(b+b'*s)+2*Λ*Real.exp (2*k s-u s)+μ⁻¹^2*X.energy u s+Y.energy u s
def rate (Λ μ b' : ℝ) (k u : ℝ→ℝ) (X Y : Slice) (s : ℝ) :=
  2*b'+2*Λ*(2*deriv k s-deriv u s)*Real.exp (2*k s-u s)+
    μ⁻¹^2*X.rate u (deriv u) s+Y.rate u (deriv u) s
private def pot (Λ : ℝ) (k u Y : ℝ→ℝ) (s : ℝ) :=
  2*Λ*Real.exp (2*k s-u s)*((2*deriv k s-deriv u s)^2+wt u s*(deriv Y s)^2)
private def curvature (Λ μ : ℝ) (k u Y : ℝ→ℝ) (X Z : Slice) (s : ℝ) :=
  pot Λ k u Y s+μ⁻¹^2*X.index u (deriv u) (deriv Y) s+Z.index u (deriv u) (deriv Y) s

private theorem second_zero {f g h : ℝ→ℝ} (df : ∀s∈Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    (dg : ∀s∈Ioo (0:ℝ) 1, HasDerivAt g (h s) s) (eq : ∀s∈Icc (0:ℝ) 1, f s=f 0) :
    ∀s∈Ioo (0:ℝ) 1, h s=0 := by
  have g0 (s : ℝ) (i : s∈Ioo (0:ℝ) 1) : g s=0 := by
    have same : f =ᶠ[𝓝 s] fun _ => f 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds i] with t j using eq t (Ioo_subset_Icc_self j)
    exact (df _ (Ioo_subset_Icc_self i)).deriv.symm.trans (same.deriv_eq.trans (deriv_const _ _))
  intro s i
  have same : g =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds i] with t j using g0 t j
  exact (dg s i).deriv.symm.trans (same.deriv_eq.trans (deriv_const _ _))

private theorem null_speed (u p q : ℝ→ℝ) (X : Slice) (s : ℝ)
    (h : X.index u p q s=0) (hq : q s=0) : X.v s=0 := by
  unfold Slice.index indexForm at h
  rw [hq] at h
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at h
  unfold wt at h
  have a:=mul_nonneg (Real.exp_pos (-2*u s)).le (sq_nonneg (X.z s-p s*X.Z s))
  have b:=mul_nonneg (Real.exp_pos (-2*u s)).le (sq_nonneg (p s*X.Z s))
  exact sq_eq_zero_iff.mp (by nlinarith only [h,a,b,sq_nonneg (X.v s)] : (X.v s)^2=0)

/-- Along a true hyperbolic geodesic together with its two spatial Jacobi
fields, equal endpoint constraints give the initial sign. Equality in the
initial supporting-plane inequality determines all four null velocities.
The derivative of the constraint does not enter the premises. -/
theorem segment_rigidity {Λ μ b b' : ℝ} (hl : 0<Λ) (hm : μ≠0)
    {k u Y : ℝ→ℝ} {X Z : Slice}
    (smooth : ∀s∈Icc (0:ℝ) 1, DifferentiableAt ℝ k s ∧ DifferentiableAt ℝ u s ∧
      HasDerivAt (deriv k) 0 s ∧ HasDerivAt (deriv u) (-wt u s*(deriv Y s)^2) s ∧
      X.Regular u (deriv u) (deriv Y) s ∧ Z.Regular u (deriv u) (deriv Y) s)
    (ends : constraint Λ μ b b' k u X Z 0=constraint Λ μ b b' k u X Z 1) :
    rate Λ μ b' k u X Z 0≤0 ∧ (rate Λ μ b' k u X Z 0=0 →
      ∀ s∈Ioo (0:ℝ) 1, 2*deriv k s=deriv u s ∧ deriv Y s=0 ∧ X.v s=0 ∧ Z.v s=0) := by
  let F:=constraint Λ μ b b' k u X Z
  let G:=rate Λ μ b' k u X Z
  let H:=curvature Λ μ k u Y X Z
  have all (s : ℝ) (i : s∈Icc (0:ℝ) 1) : HasDerivAt F (G s) s ∧ HasDerivAt G (H s) s := by
    obtain ⟨K,U,K2,U2,J,J'⟩:=smooth s i
    have U2' : HasDerivAt (deriv u) (-Real.exp (-(2*u s))*(deriv Y s)^2) s := by
      simpa only [wt,neg_mul] using U2
    obtain ⟨c,d,_,_⟩ := routhian_geodesic_second_deriv hl K.hasDerivAt K2 U.hasDerivAt U2'
    have x:=kinetic_hasDerivAt U.hasDerivAt J.dV J.dZ
    have z:=kinetic_hasDerivAt U.hasDerivAt J'.dV J'.dZ
    have xx:=kineticRate_hasDerivAt U.hasDerivAt U2 J.dV J.dZ J.dv J.dz
    have zz:=kineticRate_hasDerivAt U.hasDerivAt U2 J'.dV J'.dZ J'.dv J'.dz
    have lin : HasDerivAt (fun t : ℝ => 2*(b+b'*t)) (2*b') s := by
      simpa using (((hasDerivAt_id s).const_mul b').const_add b).const_mul 2
    refine ⟨(((lin.add c).add (x.const_mul (μ⁻¹^2))).add z),?_⟩
    apply ((((d.const_add (2*b')).add (xx.const_mul (μ⁻¹^2))).add zz)).congr_deriv
    dsimp [H,curvature,pot,wt,Slice.index]; ring
  have positivityH (s : ℝ) : 0≤H s := by
    have xx:=index_nonneg u (deriv u) (deriv Y) X.V X.Z X.v X.z s
    have zz:=index_nonneg u (deriv u) (deriv Y) Z.V Z.Z Z.v Z.z s
    change 0≤pot Λ k u Y s+μ⁻¹^2*indexForm _ _ _ _ _ _ _ s+indexForm _ _ _ _ _ _ _ s
    unfold pot wt
    positivity
  have dF := fun s i => (all s i).1
  have dG := fun s i => (all s (Ioo_subset_Icc_self i)).2
  obtain ⟨sign,eq⟩:=constraint_support dF dG (fun s _ => positivityH s) ends
  refine ⟨sign,?_⟩
  intro vanish s i
  have h:=second_zero dF dG (eq vanish) s i
  have x : 0≤X.index u (deriv u) (deriv Y) s:=index_nonneg _ _ _ _ _ _ _ _
  have z : 0≤Z.index u (deriv u) (deriv Y) s:=index_nonneg _ _ _ _ _ _ _ _
  have m : 0<(μ⁻¹)^2:=sq_pos_of_ne_zero (inv_ne_zero hm)
  have t : 0≤pot Λ k u Y s:=by unfold pot wt; positivity
  change pot Λ k u Y s+μ⁻¹^2*X.index _ _ _ s+Z.index _ _ _ s=0 at h
  have mx:=mul_nonneg m.le x
  have p0 : pot Λ k u Y s=0 := by linarith
  have x0 : μ⁻¹^2*X.index u (deriv u) (deriv Y) s=0 := by linarith
  have z0 : Z.index u (deriv u) (deriv Y) s=0 := by linarith
  obtain ⟨sp,y0⟩:= (potential_null_iff hl).mp p0
  exact ⟨sp,y0,null_speed _ _ _ _ _ ((mul_eq_zero.mp x0).resolve_left m.ne') y0,
     null_speed _ _ _ _ _ z0 y0⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
