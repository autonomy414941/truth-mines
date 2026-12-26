module

public import TruthMines.Results.EDSAbelianUnits.ChartFactors
public import TruthMines.Results.EDSAbelianUnits.Refined
public import TruthMines.Results.EDSAbelianUnits.UnitAction
public import TruthMines.Results.EDSStrongLogLinear.Instance

/-! The Abelian permutation subgroup induces a coordinate action
on each actual chart of the rational EDS simple head. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.ChartInstance

open TruthMines.Core.Automata
open TruthMines.EDS
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.DFAConclusion
open TruthMines.Results.EDSStrongLogLinear
open TruthMines.Results.EDSStrongLogLinear.Quotients
open TruthMines.Results.EDSStrongLogLinear.Differences
open TruthMines.Results.EDSStrongLogLinear.Charts
open TruthMines.Results.EDSStrongLogLinear.Coordinates
open TruthMines.Results.EDSStrongLogLinear.Routing
open TruthMines.Results.EDSAbelianUnits.FibreAction

variable {Q A V G : Type*} [Fintype Q] [DecidableEq Q] [CommGroup G]
variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V]
variable (M : Automaton Q A) {E : Setoid Q} (hE : Stable (R := E) M)
variable (π : differenceSpace E.r →ₗ[ℚ] V)
variable {Δ : transitionMonoid M →* Module.End ℚ V} (D : IrreducibleBlockData Δ)
variable (hπ : Instance.Compatible (Δ := Δ) M hE π)
variable (σ : G →* Equiv.Perm Q) (μ : G →* transitionMonoid M)
variable (hμ : ∀ g x, (μ g).val x = σ g x)

noncomputable section

def quotientPoint {R : Setoid Q} (hR : Stable (R := R) M) : G →* Equiv.Perm (Quotient R) where
  toFun g := {
    toFun := Quotient.map (σ g) (fun {x y} h => by
      rw [← hμ,← hμ]
      exact value_stable M hR (μ g) h)
    invFun := Quotient.map (σ g⁻¹) (fun {x y} h => by
      rw [← hμ,← hμ]
      exact value_stable M hR (μ g⁻¹) h)
    left_inv := fun x => Quotient.inductionOn x (fun p => congrArg (Quotient.mk R) (inv_cancel σ g p))
    right_inv := fun x => Quotient.inductionOn x (fun p => congrArg (Quotient.mk R) (cancel_inv σ g p))
  }
  map_one' := Equiv.ext fun x => Quotient.inductionOn x (fun p => by
    change Quotient.mk R (σ 1 p) = Quotient.mk R p
    rw [map_one]
    rfl)
  map_mul' g h := Equiv.ext fun x => Quotient.inductionOn x (fun p => by
    change Quotient.mk R (σ (g*h) p) = Quotient.mk R (σ g (σ h p))
    rw [map_mul]
    rfl)

abbrev codePoint := quotientPoint M σ μ hμ (Instance.stable_code M hE π hπ)
abbrev cloudPoint := quotientPoint M σ μ hμ (Instance.stable_cloud M hE π D hπ)

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem proj_compatible (g : G) (p : Quotient (codeEq E π)) :
    (Instance.chartModel M hE π D hπ).part (codePoint M hE π hπ σ μ hμ g p) =
    cloudPoint M hE π D hπ σ μ hμ g ((Instance.chartModel M hE π D hπ).part p) :=
  Quotient.inductionOn p (fun _ => rfl)

omit [Fintype Q] [DecidableEq Q] [FiniteDimensional ℚ V] [Nontrivial V] in
include hμ hπ in
theorem read_equivariant (g : G) (i : D.I) {x y : Q} (hr : E.r x y) :
    coord D (UnitAction.perm D μ g i) (chart E π (σ g x)) =
      coord D (UnitAction.perm D μ g i) (chart E π (σ g y)) ↔
    coord D i (chart E π x) = coord D i (chart E π y) := by
  have hAct := chart_action E π (Instance.transform M)
    (Instance.stable_transform M hE) hπ (μ g) hr
  change chart E π ((μ g).val x) - chart E π ((μ g).val y) =
    Δ (μ g) (chart E π x - chart E π y) at hAct
  rw [hμ,hμ] at hAct
  have hDiff : coord D (UnitAction.perm D μ g i) (chart E π (σ g x)) -
      coord D (UnitAction.perm D μ g i) (chart E π (σ g y)) =
    Δ (μ g) (coord D i (chart E π x) - coord D i (chart E π y)) := by
    rw [← map_sub,← map_sub,hAct,UnitAction.transport_coord]
  have hinj : Function.Injective (Δ (μ g)) := by
    apply Function.LeftInverse.injective (g := Δ (μ g⁻¹))
    intro v
    change (Δ (μ g⁻¹) * Δ (μ g)) v = v
    rw [← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
    rfl
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply hinj
    rw [h,sub_self] at hDiff
    simpa only [map_zero] using hDiff.symm
  · intro h
    apply sub_eq_zero.mp
    rwa [h,sub_self,map_zero] at hDiff

def Chart (c : Quotient (cloudEq E π D)) :=
  {p : Quotient (codeEq E π) // (Instance.chartModel M hE π D hπ).part p = c}

def group (c : Quotient (cloudEq E π D)) :=
  stabilizer (cloudPoint M hE π D hπ σ μ hμ) c

instance (c : Quotient (cloudEq E π D)) :
    CommGroup (group M hE π D hπ σ μ hμ c) :=
  inferInstanceAs (CommGroup ↥(stabilizer (cloudPoint M hE π D hπ σ μ hμ) c))

def action (c : Quotient (cloudEq E π D)) :
    ChartProduct.CoordinateAction (group M hE π D hπ σ μ hμ c) (Chart M hE π D hπ c) D.I V where
  point := onFibre (codePoint M hE π hπ σ μ hμ) (cloudPoint M hE π D hπ σ μ hμ)
    (Instance.chartModel M hE π D hπ).part (proj_compatible M hE π D hπ σ μ hμ) c
  slot := (UnitAction.perm D μ).comp (stabilizer (cloudPoint M hE π D hπ σ μ hμ) c).subtype
  read p i := (Instance.chartModel M hE π D hπ).read p.val i
  same_read g i x y := by
    obtain ⟨p,hp⟩ := x
    obtain ⟨q,hq⟩ := y
    obtain ⟨p,rfl⟩ := Quotient.exists_rep p
    obtain ⟨q,rfl⟩ := Quotient.exists_rep q
    have hr : E.r p q := cloud_finer E π D (Quotient.exact (hp.trans hq.symm))
    exact read_equivariant M hE π D hπ σ μ hμ g.val i hr

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem read_injective (c : Quotient (cloudEq E π D)) :
    Function.Injective (action M hE π D hπ σ μ hμ c).read := by
  intro x y he
  apply Subtype.ext
  exact (Instance.chartModel M hE π D hπ).decode _ _ (x.property.trans y.property.symm) (congrFun he)

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem transitive (hT : ∀ x y : Q, ∃ g, σ g x = y) (c : Quotient (cloudEq E π D))
    (x y : Chart M hE π D hπ c) :
    ∃ g, (action M hE π D hπ σ μ hμ c).point g x = y := by
  have ht : ∀ x y : Quotient (codeEq E π), ∃ g, codePoint M hE π hπ σ μ hμ g x = y := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q
    obtain ⟨g,hg⟩ := hT p q
    exact ⟨g,congrArg (Quotient.mk _) hg⟩
  exact fibre_transitive _ _ _ (proj_compatible M hE π D hπ σ μ hμ) ht c x y

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem unique_output :
    Refined.UniqueOutput (Instance.chartModel M hE π D hπ) := by
  intro a j k i h₁ h₂
  change back D (namedLetter M a) j = some i at h₁
  change back D (namedLetter M a) k = some i at h₂
  exact Option.some.inj (((back_some D _ _ _).1 h₁).symm.trans ((back_some D _ _ _).1 h₂))

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem chart_connected [Fintype (Quotient (codeEq E π))]
    [DecidableEq (Quotient (cloudEq E π D))] :
    Refined.Connected (Instance.chartModel M hE π D hπ) := by
  intro x y hy
  let X := Instance.chartModel M hE π D hπ
  have mem' (p : Quotient (codeEq E π)) (hp : X.part p = X.part x) :
      p ∈ cloud X (X.part x) := by simp [cloud,hp]
  have hp := Instance.model_connected M hE π D hπ (X.part x) x (mem' x rfl) y (mem' y hy)
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih =>
    obtain ⟨hu,hv,i,hh⟩ := he
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    exact (ih hu').tail ⟨i,hu',hv',hu'.trans hv'.symm,hh⟩

end

end TruthMines.Results.EDSAbelianUnits.ChartInstance
