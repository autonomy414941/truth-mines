import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section

namespace CasselsScalarObstructionLiftScratch

variable {G A B C : Type} [Group G] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable (α : G →* AddMonoid.End A) (β : G →* AddMonoid.End B) (γ : G →* AddMonoid.End C)

def d₁ (f : G → A) (g h : G) : A := α g (f h) - f (g*h) + f g

def d₂ (f : G → G → A) (g h k : G) : A :=
  α g (f h k) - f (g*h) k + f g (h*k) - f g h

theorem d₂_d₁ (f : G → A) (g h k : G) : d₂ α (d₁ α f) g h k = 0 := by
  simp only [d₁,d₂,map_add,map_sub,map_mul,mul_assoc]
  have he : (α g * α h) (f k) = α g (α h (f k)) := rfl
  rw [he]
  abel

theorem d₂_sub (x y : G → G → A) (g h k : G) :
    d₂ α (fun g h => x g h - y g h) g h k = d₂ α x g h k - d₂ α y g h k := by
  simp only [d₂,map_sub]
  abel

theorem d₁_map (i : A →+ B) (hi : ∀ g a, i (α g a) = β g (i a))
    (f : G → A) (g h : G) :
    d₁ β (fun g => i (f g)) g h = i (d₁ α f g h) := by
  simp only [d₁,map_sub,map_add,hi]

theorem d₂_map (i : A →+ B) (hi : ∀ g a, i (α g a) = β g (i a))
    (f : G → G → A) (g h k : G) :
    d₂ β (fun g h => i (f g h)) g h k = i (d₂ α f g h k) := by
  simp only [d₂,map_sub,map_add,hi]

/-- Cochain form of the scalar obstruction lift. For the idèlic
short exact sequence, J is the actual idèlic primitive, and Z is a
degree-two cocycle lifting its projected class (at a common finite
stage). The output kills precisely the scalar class that arises in
the homogeneous-space construction. -/
theorem scalarObstruction_lift
    (i : A →+ B) (p : B →+ C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hExact : ∀ b : B, p b = 0 ↔ ∃ a : A, i a = b)
    (hig : ∀ g a, i (α g a) = β g (i a)) (hpg : ∀ g b, p (β g b) = γ g (p b))
    (u : G → G → G → A) (J Z : G → G → B) (q : G → C)
    (hJ : ∀ g h k, d₂ β J g h k = i (u g h k))
    (hZ : ∀ g h k, d₂ β Z g h k = 0)
    (hq : ∀ g h, p (J g h) - p (Z g h) = d₁ γ q g h) :
    ∃ t : G → G → A, ∀ g h k, d₂ α t g h k = u g h k := by
  choose Q hQ using fun g : G => hp (q g)
  have hz (g h : G) : p (J g h - Z g h - d₁ β Q g h) = 0 := by
    rw [map_sub,map_sub,hq,← d₁_map β γ p hpg]
    have he : (fun g => p (Q g)) = q := funext hQ
    rw [he,sub_self]
  choose t ht using fun g h => (hExact _).1 (hz g h)
  refine ⟨t,?_⟩
  have ht' : (fun (g h : G) => i (t g h)) =
      fun g h => J g h - Z g h - d₁ β Q g h := by funext g h; exact ht g h
  intro g h k
  apply hi
  rw [← d₂_map α β i hig,ht',d₂_sub,d₂_sub,d₂_d₁,hZ,hJ,sub_zero,sub_zero]

#print axioms scalarObstruction_lift

end CasselsScalarObstructionLiftScratch
