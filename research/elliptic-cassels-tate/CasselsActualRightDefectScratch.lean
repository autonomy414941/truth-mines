import CasselsRightScalarDefectScratch
import CasselsSplitThetaDefectScratch
import Mathlib.Topology.Algebra.Group.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsActualRightDefectScratch

open CasselsRightScalarDefectScratch CasselsSplitThetaDefectScratch

variable {G C X M N : Type} [Group G] [CommGroup C] [Group X] [CommGroup M] [CommGroup N]
variable [MulDistribMulAction G C] [MulDistribMulAction G X] [MulDistribMulAction G M]
variable [MulDistribMulAction G N]
variable (S : GroupExtension C X M) (split : N →* X)

/-- A genuine lift of a locally constant cochain along the extension.
Neither a group section nor a topological extension is assumed. -/
def thetaLift (a : G → M) (g : G) : X := (S.rightHom_surjective (a g)).choose

theorem thetaLift_projects (a : G → M) (g : G) :
    S.rightHom (thetaLift S a g) = a g := (S.rightHom_surjective (a g)).choose_spec

theorem thetaLift_locallyConstant [TopologicalSpace G]
    (a : G → M) (ha : IsLocallyConstant a) : IsLocallyConstant (thetaLift S a) :=
  ha.comp (fun m => (S.rightHom_surjective m).choose)

/-- Actual central defect of arbitrary lifts of the upper cochain. -/
def rightDefect (x : G → X) (δ : G → G → N) (g h : G) : C :=
  rightScalar S (x g * (g • x h)) (x (g*h) * split (δ g h))

variable (hπG : ∀ (g : G) (x : X), S.rightHom (g • x) = g • S.rightHom x)
variable (a : G → M) (x : G → X) (hx : ∀ g, S.rightHom (x g) = a g)
variable (δ : G → G → N)
variable (hδa : ∀ g h, a g * (g • a h) = a (g*h) * S.rightHom (split (δ g h)))

include hπG hx hδa in
theorem rightDefect_spec (g h : G) :
    x g * (g • x h) = S.inl (rightDefect S split x δ g h) *
      (x (g*h) * split (δ g h)) := by
  apply rightScalar_spec
  simpa only [map_mul,hπG,hx] using hδa g h

variable (hιG : ∀ (g : G) c, g • S.inl c = S.inl (g • c))
variable (hCentral : ∀ c y, Commute (S.inl c) y)
variable (hSplitG : ∀ (g : G) n, g • split n = split (g • n))

include hπG hx hδa hιG hCentral hSplitG in
/-- For these actual central defects, the boundary in the first cup
argument is exactly the differential (not its square). -/
theorem rightDefect_differential
    (e : N → X → C)
    (he : ∀ n y, split n * y = S.inl (e n y) * (y * split n))
    (hδ : ∀ g h k, δ (g*h) k * δ g h = δ g (h*k) * (g • δ h k))
    (g h k : G) :
    ((g • rightDefect S split x δ h k) * rightDefect S split x δ g (h*k)) /
      (rightDefect S split x δ g h * rightDefect S split x δ (g*h) k) =
        e (δ g h) ((g*h) • x k) :=
  right_defect_differential S.inl split hCentral e he S.inl_injective hιG hSplitG
    x δ (rightDefect S split x δ) hδ (rightDefect_spec S split hπG a x hx δ hδa) g h k

include hπG hx hδa hιG hCentral in
/-- Replacing a lift by a central multiple changes the right defect by an
honest scalar coboundary, computed pointwise with the same orientation. -/
theorem rightDefect_shift_lift
    (x' : G → X) (hx' : ∀ g, S.rightHom (x' g) = a g) (g h : G) :
    let b := fun k => rightScalar S (x' k) (x k)
    rightDefect S split x' δ g h =
      ((b g * (g • b h)) / b (g*h)) * rightDefect S split x δ g h := by
  dsimp only
  let b := fun k => rightScalar S (x' k) (x k)
  let c := rightDefect S split x δ g h
  let c' := rightDefect S split x' δ g h
  have hb (k : G) : x' k = S.inl (b k) * x k :=
    rightScalar_spec S _ _ ((hx' k).trans (hx k).symm)
  have hp := rightDefect_spec S split hπG a x hx δ hδa g h
  have hp' := rightDefect_spec S split hπG a x' hx' δ hδa g h
  let L := x (g*h) * split (δ g h)
  have hL : S.inl (c' * b (g*h)) * L = S.inl (b g * (g • b h) * c) * L := by
    calc
      _ = S.inl c' * (x' (g*h) * split (δ g h)) := by
        rw [hb,map_mul]; simp only [L,mul_assoc]
      _ = x' g * (g • x' h) := hp'.symm
      _ = (S.inl (b g) * x g) * (S.inl (g • b h) * (g • x h)) := by
        rw [hb g,hb h,smul_mul',hιG]
      _ = S.inl (b g * (g • b h)) * (x g * (g • x h)) := by
        calc
          _ = S.inl (b g) * ((x g * S.inl (g • b h)) * (g • x h)) := by
            simp only [mul_assoc]
          _ = _ := by rw [(hCentral (g • b h) (x g)).eq.symm,map_mul]; simp only [mul_assoc]
      _ = _ := by simp only [hp,map_mul,c,L,mul_assoc]
  have hc := S.inl_injective (mul_right_cancel hL)
  change c' = ((b g * (g • b h)) / b (g*h)) * c
  exact (eq_div_iff_mul_eq'.2 hc).trans (by simp only [div_eq_mul_inv]; ac_rfl)

section LocallyConstant

open Filter Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Local constancy follows from locally constant lifts and individual
orbits, even though the whole theta lift was chosen only as a section of sets. -/
theorem rightDefect_locallyConstant
    (hxLC : IsLocallyConstant x)
    (hOrb : ∀ y : X, IsLocallyConstant (fun g : G => g • y))
    (hδLC : IsLocallyConstant (fun p : G × G => δ p.1 p.2)) :
    IsLocallyConstant (fun p : G × G => rightDefect S split x δ p.1 p.2) := by
  have hX2 := hxLC.comp_continuous (continuous_snd : Continuous (Prod.snd : G × G → G))
  have hAct : IsLocallyConstant (fun p : G × G => p.1 • x p.2) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      have ho := (hOrb (x p.2)).comp_continuous (continuous_fst : Continuous (Prod.fst : G × G → G))
      filter_upwards [hX2.eventually_eq p,ho.eventually_eq p] with q hq hq'
      change x q.2 = x p.2 at hq
      rw [hq]
      exact hq'
  apply rightScalar_locallyConstant
  · exact (hxLC.comp_continuous continuous_fst).comp₂ hAct (· * ·)
  · exact (hxLC.comp_continuous continuous_mul).comp₂ (hδLC.comp split) (· * ·)

end LocallyConstant

#print axioms thetaLift_projects
#print axioms rightDefect_differential
#print axioms rightDefect_shift_lift
#print axioms rightDefect_locallyConstant

end CasselsActualRightDefectScratch
