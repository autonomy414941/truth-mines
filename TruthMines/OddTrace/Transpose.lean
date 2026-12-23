module

public import TruthMines.OddTrace.Incidence
public import TruthMines.OddTrace.Identity

/-!
# Point multiplicities and transpose

Each of the two solutions of the incidence relation has multiplicity
one. Reversing this polynomial incidence gives the reverse rotation.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Cover
open scoped Classical

variable {k : Type*} [Field k] [CharZero k] {g σ τ ζ : k}

omit [CharZero k] in
theorem pair_coeff (x y z : Surface g σ) (hne : x ≠ y) :
    (pt x + pt y) z = if z = x ∨ z = y then 1 else 0 := by
  by_cases ex : z = x
  · subst z
    simp [pt,hne.symm]
  by_cases ey : z = y
  · subst z
    simp [pt,hne]
  simp [pt,ex,ey]

theorem hyper_coeff (x y : Surface g σ) :
    hyper g σ (pt x) y = if y.x = x.x then 1 else 0 := by
  rw [first_fiber]
  simp only [hyper,LinearMap.add_apply,LinearMap.id_apply,flip_pt]
  rw [pair_coeff x x.reverse y (Surface.reverse_ne x).symm]
  by_cases e : y = x ∨ y = x.reverse <;> simp only [e, ↓reduceIte]

variable (h : IsPrimitiveRoot ζ 5) {i : ℤ}

include h

theorem distinct (hi : ¬(5 : ℤ) ∣ 2*i) : ζ^i ≠ (ζ^i)⁻¹ := by
  intro e
  apply hi
  apply (h.zpow_eq_one_iff_dvd _).mp
  rw [two_mul, zpow_add₀ (fifth_ne h.pow_eq_one)]
  exact (congrArg (fun t => t*ζ^i) e).trans (inv_mul_cancel₀ (fifth_ne (fifth_power h i)))

theorem incident_reverse (hs : σ^2 = 1) (ht : τ^2 = 1)
    (hi : ¬(5 : ℤ) ∣ 2*i) (x : Surface g σ) (y : Surface g τ) :
    Incident (ζ^i) x y ↔ Incident (ζ^(-i)) y x := by
  have hn : ¬(5 : ℤ) ∣ 2*(-i) := by rw [mul_neg,dvd_neg];exact hi
  rw [incident_iff hs ht (fifth_power h i) (distinct h hi),
    incident_iff ht hs (fifth_power h (-i)) (distinct h hn)]
  constructor
  · rintro ⟨a,rfl,rfl⟩
    refine ⟨step h i a,rfl,?_⟩
    change project hs a = project hs (step h (-i) (step h i a))
    rw [step_step,neg_add_cancel,step_zero]
  · rintro ⟨a,rfl,rfl⟩
    refine ⟨step h (-i) a,rfl,?_⟩
    change project ht a = project ht (step h i (step h (-i) a))
    rw [step_step,add_neg_cancel,step_zero]

variable [IsAlgClosed k]

theorem link_coeff (hs : σ^2 = 1) (ht : τ^2 = 1) (hi : ¬(5 : ℤ) ∣ 2*i)
    (x : Surface g σ) (y : Surface g τ) :
    link h g hs ht i (pt x) y = if Incident (ζ^i) x y then 1 else 0 := by
  obtain ⟨a,rfl⟩ := project_surjective hs x
  have hm : project ht (step h i a) ≠ project ht (step h i (deck hs a)) :=
    turn_ne hs ht (fifth_power h i) (distinct h hi) a
  rw [link_at,entry,pair_coeff _ _ y hm]
  rw [incident_iff hs ht (fifth_power h i) (distinct h hi)]
  apply if_congr _ rfl rfl
  constructor
  · rintro (e|e)
    · exact ⟨a,rfl,e⟩
    · exact ⟨deck hs a,(project_deck hs a).symm,e⟩
  · rintro ⟨b,hb,he⟩
    rcases (fiber hs b a).mp hb.symm with rfl|rfl
    · exact Or.inl he
    · exact Or.inr he

theorem transpose (hs : σ^2 = 1) (ht : τ^2 = 1) (hi : ¬(5 : ℤ) ∣ 2*i)
    (x : Surface g σ) (y : Surface g τ) :
    link h g hs ht i (pt x) y = link h g ht hs (-i) (pt y) x := by
  have hn : ¬(5 : ℤ) ∣ 2*(-i) := by rw [mul_neg,dvd_neg];exact hi
  rw [link_coeff h hs ht hi,link_coeff h ht hs hn,incident_reverse h hs ht hi]

end Twist

end

end TruthMines.OddTrace
