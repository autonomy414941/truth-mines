module

public import TruthMines.OddTrace.Scheme
public import TruthMines.OddTrace.Gram
public import TruthMines.OddTrace.Denominator
public import TruthMines.OddTrace.Images

/-!
# The action on algebraic cycles of the affine surfaces

For a chosen value of the base parameter, extract coefficients on
the regular geometric fiber. The link on this fiber is an integral
operator on the algebraic cycles of the two affine schemes. Its
coefficients are exactly the polynomial incidence indicators.
The adjoint identity includes both rational quotient corrections.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Affine

open AlgebraicGeometry
open scoped Classical

variable {k : Type*} [Field k] {P : Polynomial k} {s σ τ υ ζ : k}

abbrev Z (P : Polynomial k) (σ : k) := AlgebraicCycle (model P σ) ℤ

def extract (P : Polynomial k) (s σ : k) : Z P σ →ₗ[ℤ] Cycles (P.eval s) σ where
  toFun a := Finsupp.ofSupportFinite (fun x => a (point x))
    (a.finite_support.preimage point_injective.injOn)
  map_add' a b := by ext; rfl
  map_smul' n a := by ext; rfl

@[simp] theorem extract_apply (a : Z P σ) (x : Surface (P.eval s) σ) :
    extract P s σ a x = a (point x) := rfl

@[simp] theorem extract_realize (x : Cycles (P.eval s) σ) :
    extract P s σ (realize P s σ x) = x := by
  ext y
  exact realize_coeff x y

def act (P : Polynomial k) (s : k) (f : Correspondence (P.eval s) σ τ) : Z P σ →ₗ[ℤ] Z P τ :=
  (realize P s τ).comp (f.comp (extract P s σ))

theorem act_realize (f : Correspondence (P.eval s) σ τ) (x : Cycles (P.eval s) σ) :
    act P s f (realize P s σ x) = realize P s τ (f x) := by
  simp [act]

theorem act_act (f : Correspondence (P.eval s) τ υ) (g : Correspondence (P.eval s) σ τ)
    (x : Z P σ) :
    act P s f (act P s g x) = realize P s υ (f (g (extract P s σ x))) := by
  simp [act]

def single (x : Surface (P.eval s) σ) : Z P σ :=
  Function.locallyFinsuppWithin.single (point x) 1

theorem at_single (f : Correspondence (P.eval s) σ τ)
    (x : Surface (P.eval s) σ) (y : Surface (P.eval s) τ) :
    act P s f (single x) (point y) = f (pt x) y := by
  rw [single,← realize_pt,act_realize,realize_coeff]

variable [CharZero k] [IsAlgClosed k] (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

theorem equations_link {i : ℤ} (hi : ¬ (5 : ℤ) ∣ 2*i)
    (x : Surface (P.eval s) σ) (y : Surface (P.eval s) τ) :
    act P s (link h _ hs ht i) (single x) (point y) =
      if Incident (ζ^i) x y then 1 else 0 := by
  rw [at_single,link_coeff h hs ht hi]

theorem reversed {i : ℤ} (hi : ¬ (5 : ℤ) ∣ 2*i)
    (x : Surface (P.eval s) σ) (y : Surface (P.eval s) τ) :
    act P s (link h _ hs ht i) (single x) (point y) =
      act P s (link h _ ht hs (-i)) (single y) (point x) := by
  rw [at_single,at_single,transpose h hs ht hi]

theorem planes (hg : P.eval s ≠ 2*σ)
    (x y : Surface (P.eval s) σ) :
    act P s (hyper _ σ) (single x) (point y) = (if y.x = x.x then 1 else 0) ∧
    act P s (pentagon h _ hs) (single x) (point y) = (if plane y = plane x then 1 else 0) := by
  rw [at_single,at_single,hyper_coeff,pentagon_coeff h hs hg]
  exact ⟨rfl,rfl⟩

/-- The projection onto the regular fiber, before either rational quotient. -/
def keep (P : Polynomial k) (s σ : k) (x : Z P σ) : Z P σ :=
  realize P s σ (extract P s σ x)

theorem corrected (he : σ = -τ) (s : k) (x : Z P σ) :
    let F := act P s (link h _ hs ht 2)
    let F' := act P s (link h _ ht hs (-2))
    let A := act P s (adjacent h _ hs)
    let H := act P s (hyper _ σ)
    F' (F x) = 2 • keep P s σ x - A x + H (A x) := by
  dsimp only
  rw [act_act,second_gram h hs ht he,act_act,map_add,map_sub,map_nsmul]
  rfl

end Affine

end Twist

end

end TruthMines.OddTrace
