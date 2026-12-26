module

public import TruthMines.Results.EDSAbelianUnits.ChartInstance
public import TruthMines.Results.EDSAbelianUnits.TransportCount

/-! Attaching the factor atlas and transporting its return budget
between actual charts of the EDS action. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.AtlasInstance

open TruthMines.Core.Automata
open TruthMines.EDS
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSStrongLogLinear
open TruthMines.Results.EDSStrongLogLinear.Quotients
open TruthMines.Results.EDSStrongLogLinear.Differences
open TruthMines.Results.EDSStrongLogLinear.Charts
open TruthMines.Results.EDSStrongLogLinear.Routing
open TruthMines.Results.EDSStrongLogLinear.ValueBudget
open TruthMines.Results.EDSAbelianUnits.FibreAction
open TruthMines.Results.EDSAbelianUnits.ChartInstance
open TruthMines.Results.EDSAbelianUnits.ChartAtlas
open TruthMines.Results.EDSAbelianUnits.TransportCount

variable {Q A V G : Type*} [Fintype Q] [DecidableEq Q] [CommGroup G]
variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V]
variable (M : Automaton Q A) {E : Setoid Q} (hE : Stable (R := E) M)
variable (π : differenceSpace E.r →ₗ[ℚ] V)
variable {Δ : transitionMonoid M →* Module.End ℚ V} (D : IrreducibleBlockData Δ)
variable (hπ : Instance.Compatible (Δ := Δ) M hE π)
variable (σ : G →* Equiv.Perm Q) (μ : G →* transitionMonoid M)
variable (hμ : ∀ g x, (μ g).val x = σ g x)

noncomputable abbrev X := Instance.chartModel M hE π D hπ

variable [Fintype (Quotient (codeEq E π))] [DecidableEq (Quotient (cloudEq E π D))]

noncomputable section

def atlasBase (c : Quotient (cloudEq E π D)) :
    Fibre (X M hE π D hπ) c :=
  ⟨Classical.choose ((X M hE π D hπ).covers c),Classical.choose_spec ((X M hE π D hπ).covers c)⟩

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem lift_path (c : Quotient (cloudEq E π D)) {p q : Quotient (codeEq E π)}
    (hp : (X M hE π D hπ).part p = c) (hq : (X M hE π D hπ).part q = c)
    (h : Relation.ReflTransGen (Edge (X M hE π D hπ).read (cloud (X M hE π D hπ) c)) p q) :
    Relation.ReflTransGen (ChartProduct.Edge (action M hE π D hπ σ μ hμ c)) ⟨p,hp⟩ ⟨q,hq⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hE ih =>
    obtain ⟨ha,_,i,hi⟩ := hE
    exact (ih ((Finset.mem_filter.mp ha).2)).tail ⟨i,hi⟩

def atlas (hTrans : ∀ x y : Q, ∃ g, σ g x = y) (c : Quotient (cloudEq E π D)) :
    Atlas (group M hE π D hπ σ μ hμ c) (Fibre (X M hE π D hπ) c) D.I V where
  act := action M hE π D hπ σ μ hμ c
  base := atlasBase M hE π D hπ c
  injective_read := read_injective M hE π D hπ σ μ hμ c
  transitive := transitive M hE π D hπ σ μ hμ hTrans c
  connected := fun x => lift_path M hE π D hπ σ μ hμ c (atlasBase M hE π D hπ c).property x.property
    (Instance.model_connected M hE π D hπ c _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(atlasBase M hE π D hπ c).property⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩))

omit [FiniteDimensional ℚ V] [Fintype Q] [DecidableEq Q] in
theorem atlas_read (hTrans : ∀ x y : Q, ∃ g, σ g x = y) (c : Quotient (cloudEq E π D))
    (p : Fibre (X M hE π D hπ) c) (i : D.I) :
    (atlas M hE π D hπ σ μ hμ hTrans c).act.read p i = (X M hE π D hπ).read p.val i := rfl

def transport (hTrans : ∀ x y : Q, ∃ g, σ g x = y) (c d : Quotient (cloudEq E π D)) :
    Transport (X M hE π D hπ) (atlas M hE π D hπ σ μ hμ hTrans d) c := by
  have hg : ∃ g, cloudPoint M hE π D hπ σ μ hμ g c = d := by
    refine Quotient.inductionOn₂ c d ?_
    intro p q
    obtain ⟨g,hg⟩ := hTrans p q
    exact ⟨g,congrArg (Quotient.mk _) hg⟩
  let g := Classical.choose hg
  let hgd := Classical.choose_spec hg
  refine {
    point := fibreEquiv (codePoint M hE π hπ σ μ hμ) (cloudPoint M hE π D hπ σ μ hμ)
      (X M hE π D hπ).part (proj_compatible M hE π D hπ σ μ hμ) g hgd
    name := UnitAction.perm D μ g
    eq_read := ?_
  }
  rintro ⟨p,hp⟩ ⟨q,hq⟩ i
  obtain ⟨p,rfl⟩ := Quotient.exists_rep p
  obtain ⟨q,rfl⟩ := Quotient.exists_rep q
  have hr : E.r p q := cloud_finer E π D (Quotient.exact (hp.trans hq.symm))
  exact read_equivariant M hE π D hπ σ μ hμ g i hr

end

end TruthMines.Results.EDSAbelianUnits.AtlasInstance
