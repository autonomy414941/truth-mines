module

public import TruthMines.OddTrace.Intertwining

/-!
# Both norm-five multipliers and their mixed product

The two nontrivial rotations produce the conjugate multipliers
directly. Their mixed product realizes the square root of five
modulo the two rational quotients. These identities have integral
coefficients on every geometric fiber.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Cover

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g σ τ ζ : k}
  (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

theorem mixed (he : σ = -τ) (i j : ℤ) (x : Cycles g σ) :
    link h g ht hs (-i) (link h g hs ht j x) =
      link h g hs hs (j-i) x + flipCycle g σ (link h g hs hs (j+i) x) := by
  have e : τ = -σ := by rw [he,neg_neg]
  have m : (link h g ht hs (-i)).comp (link h g hs ht j) =
      link h g hs hs (j-i) + (flipCycle g σ).comp (link h g hs hs (j+i)) := by
    apply cycle_ext
    intro t
    obtain ⟨a,rfl⟩ := project_surjective hs t
    simp only [LinearMap.comp_apply,LinearMap.add_apply,link_cross h hs ht he,
      ← project_reverse,map_add,link_cross h ht hs e,step_reverse,step_step,
      Cover.reverse_twice,link_self,flip_pt,neg_neg]
    rw [show -i+j = j-i by omega,show i+j = j+i by omega,
      show -i + -j = -(j+i) by omega,show i + -j = -(j-i) by omega]
    abel
  exact LinearMap.congr_fun m x

theorem periodic (i : ℤ) : link h g hs hs (i+5) = link h g hs hs i := by
  apply cycle_ext
  intro t
  obtain ⟨a,rfl⟩ := project_surjective hs t
  rw [link_at,link_at,entry,entry,step_five,step_five]

theorem link_zero (x : Cycles g σ) : link h g hs hs 0 x = 2 • x := by
  have m : link h g hs hs 0 = 2 • (LinearMap.id : Correspondence g σ σ) := by
    apply cycle_ext
    intro t
    obtain ⟨a,rfl⟩ := project_surjective hs t
    simp [link_self,two_smul]
  rw [m,LinearMap.smul_apply,LinearMap.id_apply]

theorem second_gram (he : σ = -τ) (x : Cycles g σ) :
    link h g ht hs (-2) (link h g hs ht 2 x) =
      2 • x - adjacent h g hs x + hyper g σ (adjacent h g hs x) := by
  have e : link h g hs hs 4 = adjacent h g hs :=
    by
      have m := periodic (g := g) h hs (-1)
      norm_num at m
      exact m.trans (link_symm h hs 1)
  rw [mixed h hs ht he 2 2,sub_self,link_zero,show (2:ℤ)+2 = 4 by decide,e]
  simp only [hyper,LinearMap.add_apply,LinearMap.id_apply]
  abel

theorem root_gram (he : σ = -τ) (x : Cycles g σ) :
    link h g ht hs (-1) (link h g hs ht 2 x) =
      x + 2 • adjacent h g hs x - pentagon h g hs x + hyper g σ (distant h g hs x) := by
  have e : link h g hs hs 3 = distant h g hs :=
    by
      have m := periodic (g := g) h hs (-2)
      norm_num at m
      exact m.trans (link_symm h hs 2)
  rw [mixed h hs ht he 1 2,show (2:ℤ)-1 = 1 by decide, show (2:ℤ)+1 = 3 by decide,e]
  simp only [pentagon,hyper,LinearMap.add_apply,LinearMap.id_apply,adjacent]
  abel

theorem both_multipliers (he : σ = -τ) (x : Cycles g σ)
    (h₁ : hyper g σ x = 0) (h₂ : pentagon h g hs x = 0) :
    let a := adjacent h g hs
    let e := 2 • x - a x
    let f := 3 • x + a x
    link h g ht hs (-2) (link h g hs ht 2 x) = e ∧
      link h g ht hs (-1) (link h g hs ht 1 x) = f ∧
      link h g ht hs (-1) (link h g hs ht 2 x) = f - e ∧
      3 • e + a e = 5 • x ∧ 2 • f - a f = 5 • x := by
  have hz (i : ℤ) : hyper g σ (link h g hs hs i x) = 0 := by
    change link h g hs hs i x + flipCycle g σ (link h g hs hs i x) = 0
    change x + flipCycle g σ x = 0 at h₁
    rw [← flip_link,eq_neg_of_add_eq_zero_right h₁,map_neg,add_neg_cancel]
  have ha : adjacent h g hs (adjacent h g hs x) = x - adjacent h g hs x := by
    rw [pentagon_formula] at h₂
    exact eq_sub_of_add_eq (sub_eq_zero.mp h₂)
  dsimp only
  rw [second_gram h hs ht he,gram h hs ht he,root_gram h hs ht he,h₂,hz 1,hz 2,
    map_sub,map_add,map_nsmul,map_nsmul,ha]
  exact ⟨by abel,by abel,by abel,by abel,by abel⟩

end Twist

end

end TruthMines.OddTrace
