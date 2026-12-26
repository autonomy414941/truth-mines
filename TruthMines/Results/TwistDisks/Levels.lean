module

public import TruthMines.Results.TwistDisks.Statement
public import TruthMines.Results.TwistClusters.Budget

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Finite families indexed by the conductor -/

open DirichletCharacter TwistClusters

@[simp] theorem mem_level {q : ℕ} {x : Twist} : x ∈ level q ↔ x.q = q := by
  by_cases hq : 0 < q
  · have : NeZero q := ⟨hq.ne'⟩
    rw [level,dite_eq_left hq,mem_image]
    constructor
    · rintro ⟨χ,_,rfl⟩
      rfl
    · intro h
      subst q
      exact ⟨⟨x.χ,x.primitive⟩,mem_univ _,rfl⟩
  · rw [level,dite_eq_right hq]
    simp [ne_of_gt (lt_of_le_of_lt (not_lt.mp hq) x.pos)]

def family (Q : ℝ) := (Icc 1 ⌊Q⌋₊).biUnion level

theorem mem_family {Q : ℝ} (hQ : 0 ≤ Q) {x : Twist} :
    x ∈ family Q ↔ (x.q : ℝ) ≤ Q := by
  simp [family,mem_Icc,Nat.le_floor_iff hQ,show 1 ≤ x.q from x.pos]

theorem budget {F : Family 3} {Q : ℝ} (h : ∀ x, x ∈ F.twists) (hQ : 0 ≤ Q) :
    Budget F (family Q) Q := fun x hx => ⟨h x,(mem_family hQ).mp hx⟩

theorem sum_family {E : Type*} [AddCommMonoid E] (Q : ℝ) (f : Twist → E) :
    ∑ x ∈ family Q, f x = ∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ x ∈ level q, f x := by
  refine sum_biUnion ?_
  intro i _ j _ h
  exact disjoint_left.mpr fun _ hi hj => h ((mem_level.mp hi).symm.trans (mem_level.mp hj))

private theorem change_eq {q : ℕ} [NeZero q] {x y : Twist}
    (hx : x.q ∣ q) (hy : y.q ∣ q) (h : x.χ.changeLevel hx = y.χ.changeLevel hy) :
    x = y := by
  have he : x.q = y.q := by
    have hd := congrArg DirichletCharacter.conductor h
    rwa [conductor_changeLevel, conductor_changeLevel,x.primitive,y.primitive] at hd
  rcases x with ⟨r,hr,χ,hχ⟩
  rcases y with ⟨d,hd,ψ,hψ⟩
  change r = d at he
  subst d
  have he := changeLevel_injective hx h
  change χ = ψ at he
  subst ψ
  rfl

private theorem change_eval {q r : ℕ} (x : Twist) (h : x.q*r = q) (u : ℕ) :
    x.χ.changeLevel (show x.q ∣ q from ⟨r,h.symm⟩) u =
      if u.Coprime r then x.χ u else 0 := by
  subst q
  by_cases hr : u.Coprime r
  · rw [ite_eq_left hr]
    by_cases hx : u.Coprime x.q
    · have hu := Nat.coprime_mul_iff_right.mpr ⟨hx,hr⟩
      rw [← ZMod.coe_unitOfCoprime u hu,changeLevel_eq_cast_of_dvd,
        ZMod.coe_unitOfCoprime,ZMod.cast_natCast (dvd_mul_right _ _)]
    rw [x.χ.map_nonunit (fun h => hx ((ZMod.isUnit_iff_coprime _ _).mp h))]
    exact MulChar.map_nonunit _ (fun h => hx (Nat.coprime_mul_iff_right.mp
      ((ZMod.isUnit_iff_coprime _ _).mp h)).1)
  rw [ite_eq_right hr]
  exact MulChar.map_nonunit _ (fun h => hr (Nat.coprime_mul_iff_right.mp
    ((ZMod.isUnit_iff_coprime _ _).mp h)).2)

theorem sum_chars {q : ℕ} [NeZero q] (u : ℕ) :
    (∑ p ∈ q.divisorsAntidiagonal, ∑ x ∈ level p.1,
      if u.Coprime p.2 then x.χ u else 0) =
      ∑ χ : DirichletCharacter ℂ q, χ u := by
  let S := q.divisorsAntidiagonal.sigma (fun p => level p.1)
  have eqn (a : (_ : ℕ × ℕ) × Twist) (ha : a ∈ S) : a.2.q*a.1.2 = q := by
    rw [mem_level.mp (mem_sigma.mp ha).2]
    exact (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).1).1
  have dvd (a : (_ : ℕ × ℕ) × Twist) (ha : a ∈ S) : a.2.q ∣ q := ⟨_,(eqn a ha).symm⟩
  rw [sum_sigma' q.divisorsAntidiagonal (fun p => level p.1)
    (fun p x => if u.Coprime p.2 then x.χ u else 0)]
  refine sum_bij (fun a ha => a.2.χ.changeLevel (dvd a ha))
    (fun _ _ => mem_univ _) ?_ ?_ (fun a ha => (change_eval a.2 (eqn a ha) u).symm)
  · rintro ⟨⟨r,d⟩,x⟩ hx ⟨⟨s,e⟩,y⟩ hy h
    obtain rfl : x = y := change_eq _ _ h
    have he : d = e := Nat.eq_of_mul_eq_mul_left x.pos ((eqn _ hx).trans (eqn _ hy).symm)
    have hs : r = s := (mem_level.mp (mem_sigma.mp hx).2).symm.trans
      (mem_level.mp (mem_sigma.mp hy).2)
    rw [he,hs]
  · intro χ _
    refine ⟨⟨(χ.conductor,q/χ.conductor), ⟨χ.conductor,Nat.pos_of_ne_zero χ.conductor_ne_zero,
      χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive⟩⟩,
        mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
          ⟨Nat.mul_div_cancel' χ.conductor_dvd_level,NeZero.ne _⟩,mem_level.mpr rfl⟩,?_⟩
    exact χ.changeLevel_primitiveCharacter

end TruthMines.Results.TwistDisks
