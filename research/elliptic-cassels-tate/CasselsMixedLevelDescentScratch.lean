import CofiniteResidualConditionalScratch

open CategoryTheory Rep
open CasselsLocalResidualScratch

set_option autoImplicit false
noncomputable section

namespace CasselsMixedLevelDescentScratch

variable {G : Type} [Group G]
variable {A B S T U : Rep ℤ G}
variable (β : A →ₗ[ℤ] B →ₗ[ℤ] U) (β₂ : S →ₗ[ℤ] T →ₗ[ℤ] U)
variable (i : A ⟶ S) (p : T ⟶ B)
variable (hcompat : ∀ a : A, ∀ t : T, β₂ (i.hom a) t = β a (p.hom t))

include hcompat in
/-- A lift of a right input through the squared-level Weil pairing gives
the correction cochain for the global primitive. This checks its actual
differential, not just the degree of the proposed correction. -/
theorem right_kummer_primitive_correction
    (hβ₂ : ∀ (g : G) (x : S) (y : T), β₂ (S.ρ g x) (T.ρ g y) = U.ρ g (β₂ x y))
    (σ : G → S) (a : G → G → A)
    (ha : ∀ g h, i.hom (a g h) = d₁ σ g h)
    (ell : G → T) (hEll : ∀ g h, ell (g*h) = ell g + T.ρ g (ell h))
    (g h k : G) :
    d₂ (cup₁₁ β₂ σ ell) g h k = cup₂₁ β a (fun s => p.hom (ell s)) g h k := by
  rw [d_cup₁₁_right_cocycle β₂ hβ₂ σ ell hEll]
  have hh := hcompat (a g h) (T.ρ (g*h) (ell k))
  rw [ha g h, Rep.hom_comm_apply p (g*h) (ell k)] at hh
  exact hh

include hcompat in
/-- If the right Kummer change lifts to a cocycle at the squared level,
the residual difference is precisely the negative of the squared-level
cup of the two *local* lifts. This is the term local Kummer isotropy
must kill for descent from Selmer to Tate–Shafarevich. -/
theorem residual_change_right_kummer
    (σ ρ : G → S) (c : G → A)
    (hc : ∀ g, i.hom (c g) = σ g - ρ g)
    (b : G → B) (ell : G → T) (ε : G → G → U) (g h : G) :
    residual β c (fun s => b s + p.hom (ell s))
        (fun s t => ε s t + cup₁₁ β₂ σ ell s t) g h -
      residual β c b ε g h = -cup₁₁ β₂ ρ ell g h := by
  have hh := hcompat (c g) (T.ρ g (ell h))
  rw [hc g, Rep.hom_comm_apply p g (ell h), map_sub, LinearMap.sub_apply] at hh
  simp only [CasselsLocalResidualScratch.residual,cup₁₁,map_add]
  rw [← hh]
  abel

/-- Enlargement of the level transports the residual pointwise once the
two lift differences and right torsion cocycles are related by the
multiplication and inclusion maps for the Weil pairings. -/
theorem residual_level_compatibility
    (q : S ⟶ A) (j : B ⟶ T)
    (hm : ∀ (x : S) (y : B), β₂ x (j.hom y) = β (q.hom x) y)
    (z : G → S) (a : G → A) (hz : ∀ g, q.hom (z g) = a g)
    (b : G → B) (ε : G → G → U) :
    residual β₂ z (fun g => j.hom (b g)) ε = residual β a b ε := by
  funext g h
  have hh := hm (z g) (B.ρ g (b h))
  rw [Rep.hom_comm_apply j g (b h), hz g] at hh
  exact congrArg (fun x => x - ε g h) hh

#print axioms right_kummer_primitive_correction
#print axioms residual_change_right_kummer
#print axioms residual_level_compatibility

end CasselsMixedLevelDescentScratch
