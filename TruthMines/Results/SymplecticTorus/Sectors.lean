module

public import TruthMines.Results.SymplecticTorus.Transfer
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


lemma sector_stabilizer (f : A.sectorForms) (h : G) (he : Commute h g)
    (hs : A.same g (A.act h x) x) : A.ρ h (f.val g x) = f.val g x := by
  have e := f.property.2.2 g h x
  rw [he.eq, mul_inv_cancel_right, f.property.2.1 _ _ _ hs] at e
  exact e.symm

lemma detected (ht : Nontrivial A.orbThird) : A.hasThird := by
  obtain ⟨⟨w,f⟩, hn⟩ := exists_ne (0 : A.orbThird)
  by_cases he : w.val = 0
  · right
    have e : ∃ g x, f.val g x ≠ 0 := by
      by_contra! hf
      exact hn (Prod.ext (Subtype.ext he) (Subtype.ext (funext fun k => funext (hf k))))
    obtain ⟨g,x,h⟩ := e
    have hx : A.sector g x := Classical.byContradiction fun hh => h (f.property.1 g x hh)
    have hb : A.same g (A.act g x) x := ⟨_,hx.2,by rw [sub_self,map_zero]⟩
    exact ⟨g,x,_,hx,h,sector_stabilizer f g (Commute.refl g) hb,sector_stabilizer f⟩
  · exact Or.inl ⟨w, he, w.property⟩

/-- The full centralizer-fixed tangent space. -/
def fixedPart (A : Action G V Λ) (g : G) : Submodule ℝ V where
  carrier := { v | ∀ h, Commute h g → A.ρ h v = v }
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {u v} hu hv k he => by rw [map_add,hu k he,hv k he]
  smul_mem' := fun c v hv k he => by rw [map_smul,hv k he]

def evaluateSector (hx : A.sector g x) (hc : A.ConnectedFixed g) :
    A.sectorForms →ₗ[ℝ] A.fixedPart g where
  toFun f := ⟨f.val g x,fun h he => sector_stabilizer f h he (same_of_connected hx he hc)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma sector_bijective (ht : A.hasThird) (hx : A.sector g x) (hc : A.ConnectedFixed g) :
    Function.Bijective (evaluateSector hx hc) := by
  classical
  have rc := rigidity ht (show A.Mirror g from ⟨x,hx⟩)
  constructor
  · intro f p he
    have h₀ : f.val g x = p.val g x := congrArg (fun u : A.fixedPart g => (u : V)) he
    apply Subtype.ext
    funext h y
    by_cases hy : A.sector h y
    · obtain ⟨a,ha⟩ := rc.2.2 h ⟨y,hy⟩
      subst h
      have e := (rigidity ht (show A.Mirror _ from ⟨y,hy⟩)).2.1 _ _ hy (sector_conj hx a)
      rw [f.property.2.1 _ _ _ e, p.property.2.1 _ _ _ e, f.property.2.2, p.property.2.2, h₀]
    · rw [f.property.1 _ _ hy, p.property.1 _ _ hy]
  intro u
  have ha (h : G) : ∃ a : G, A.Mirror h → a*g*a⁻¹ = h := by
    by_cases hh : A.Mirror h
    · obtain ⟨a,he⟩ := rc.2.2 h hh
      exact ⟨a,fun _ => he⟩
    · exact ⟨1,fun he => (hh he).elim⟩
  choose a ha using ha
  have act (h b : G) (hh : A.Mirror h) (hb : b*g*b⁻¹ = h) : A.ρ (a h) u = A.ρ b u := by
    have he : Commute (b⁻¹ * a h) g := by
      change b⁻¹*a h*g = g*(b⁻¹*a h)
      calc
        _ = b⁻¹*(a h*g*(a h)⁻¹)*a h := by group
        _ = b⁻¹*(b*g*b⁻¹)*a h := by rw [ha h hh,hb]
        _ = _ := by group
    have e := u.property _ he
    rw [rho_mul] at e
    rw [← rho_apply_inv A b (A.ρ (a h) u),e]
  let f (h : G) (y : V) := if A.sector h y then A.ρ (a h) u else 0
  have hf : f ∈ A.sectorForms := by
    refine ⟨fun h y hy => ite_eq_right hy,?_,?_⟩
    · intro h y z e
      simp only [f,same_sector e]
    · intro h b y
      simp only [f,sector_equiv]
      split
      · rename_i hy
        rw [← rho_mul]
        have hh : A.Mirror h := ⟨y,hy⟩
        exact act _ _ (hh.conj b) (by rw [show b*a h*g*(b*a h)⁻¹ =
          b*(a h*g*(a h)⁻¹)*b⁻¹ by group,ha h hh])
      · rw [map_zero]
  refine ⟨⟨f,hf⟩,Subtype.ext ?_⟩
  change f g x = (u : V)
  simp only [f,hx,ite_true,act g 1 ⟨x,hx⟩ (by group),rho_one]

end TruthMines.Results.SymplecticTorus.Action
