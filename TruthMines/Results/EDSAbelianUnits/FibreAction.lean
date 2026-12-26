module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! Restrictions of compatible permutation actions to fibres. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.FibreAction

variable {G P C : Type*} [Group G]

theorem inv_cancel (ρ : G →* Equiv.Perm P) (g : G) (x : P) :
    ρ g⁻¹ (ρ g x) = x := by
  change (ρ g⁻¹ * ρ g) x = x
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

theorem cancel_inv (ρ : G →* Equiv.Perm P) (g : G) (x : P) :
    ρ g (ρ g⁻¹ x) = x := by
  simpa only [inv_inv] using inv_cancel ρ g⁻¹ x

/-- The group elements preserving a given base point. -/
def stabilizer (σ : G →* Equiv.Perm C) (c : C) : Subgroup G where
  carrier := {g | σ g c = c}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change σ g c = c at hg
    change σ h c = c at hh
    change σ (g*h) c = c
    rw [map_mul]
    change σ g (σ h c) = c
    rw [hh,hg]
  inv_mem' := by
    intro g hg
    change σ g c = c at hg
    change σ g⁻¹ c = c
    simpa only [hg] using inv_cancel σ g c

variable (ρ : G →* Equiv.Perm P) (σ : G →* Equiv.Perm C) (part : P → C)
  (hpart : ∀ g x, part (ρ g x) = σ g (part x))

/-- A group element transports fibres bijectively. -/
def fibreEquiv (g : G) {c e : C} (hg : σ g c = e) :
    {x : P // part x = c} ≃ {x : P // part x = e} where
  toFun x := ⟨ρ g x,by rw [hpart,x.property,hg]⟩
  invFun y := ⟨ρ g⁻¹ y,by
    rw [hpart,y.property,← hg,inv_cancel]⟩
  left_inv x := Subtype.ext (inv_cancel ρ g x)
  right_inv y := Subtype.ext (cancel_inv ρ g y)

/-- The setwise fibre stabilizer acts transitively on the fibre
whenever the original permutation action is transitive on points. -/
theorem fibre_transitive (hT : ∀ x y : P, ∃ g, ρ g x = y)
    (c : C) (x y : {x : P // part x = c}) :
    ∃ g : stabilizer σ c, (fibreEquiv ρ σ part hpart g.val g.property) x = y := by
  obtain ⟨g,hg⟩ := hT x y
  have hgc : σ g c = c := by
    calc
      σ g c = σ g (part x) := congrArg (σ g) x.property.symm
      _ = part (ρ g x) := (hpart g x).symm
      _ = c := by rw [hg,y.property]
  exact ⟨⟨g,hgc⟩,Subtype.ext hg⟩

def onFibre (c : C) : stabilizer σ c →* Equiv.Perm {x : P // part x = c} where
  toFun g := fibreEquiv ρ σ part hpart g.val g.property
  map_one' := Equiv.ext (fun x => Subtype.ext (by
    change ρ 1 x = x
    rw [map_one]
    rfl))
  map_mul' g h := Equiv.ext (fun x => Subtype.ext (by
    change ρ (g.val*h.val) x = ρ g.val (ρ h.val x)
    rw [map_mul]
    rfl))

/-- In a transitive commutative action, fixing a base point is
equivalent to acting trivially on the whole orbit. -/
theorem fixes_all_of_abelian (hComm : ∀ g h : G, g*h=h*g)
    (hTrans : ∀ x y : P, ∃ g, ρ g x = y) {g : G} {x : P}
    (hg : ρ g x = x) (y : P) : ρ g y = y := by
  obtain ⟨h,hh⟩ := hTrans x y
  have hc := congrArg (fun z => ρ z x) (hComm g h)
  rw [map_mul,map_mul] at hc
  change ρ g (ρ h x) = ρ h (ρ g x) at hc
  simpa only [hg,hh] using hc

end TruthMines.Results.EDSAbelianUnits.FibreAction
