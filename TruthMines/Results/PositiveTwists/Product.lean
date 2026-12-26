module

public import TruthMines.Results.PositiveTwists.Characters

/-! # Exact conductors and identity residues from primitive characters -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory DirichletCharacter
open scoped ComplexConjugate

variable {ℓ p : Nat.Primes} {q r m : ℕ}

/-- Take the product at the product level, even if the two conductors overlap. -/
def joint (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    DirichletCharacter ℂ (q*r) :=
  changeLevel (Nat.dvd_mul_right q r) χ * changeLevel (Nat.dvd_mul_left r q) ψ

theorem joint_value (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    joint χ ψ n = χ n * ψ n := by
  by_cases h : n.Coprime (q*r)
  · have hc := Nat.isCoprime_iff_coprime.mpr h
    simpa only [joint, MulChar.mul_apply, Int.cast_natCast] using congrArg₂ (· * ·)
      (changeLevel_eq_cast_of_dvd' χ (Nat.dvd_mul_right q r) hc)
      (changeLevel_eq_cast_of_dvd' ψ (Nat.dvd_mul_left r q) hc)
  rw [(joint χ ψ).map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  rw [Nat.coprime_mul_iff_right] at h
  rcases not_and_or.mp h with h|h
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h), zero_mul]
  · rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h), mul_zero]

theorem joint_inv (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (joint χ ψ)⁻¹ = joint χ⁻¹ ψ⁻¹ := by simp only [joint, map_inv, mul_inv]

theorem conductor_coprime (χ ψ : DirichletCharacter ℂ m)
    (hc : χ.conductor.Coprime ψ.conductor) : χ.conductor ∣ (χ * ψ).conductor := by
  have h := (conductor_mul_dvd_lcm_conductor (χ*ψ) ψ⁻¹).trans (Nat.lcm_dvd_mul _ _)
  rw [mul_inv_cancel_right, conductor_inv] at h
  exact hc.dvd_of_dvd_mul_right h

theorem joint_primitive [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hx : χ.IsPrimitive) (hy : ψ.IsPrimitive) (hc : q.Coprime r) :
    (joint χ ψ).IsPrimitive := by
  let a := changeLevel (Nat.dvd_mul_right q r) χ
  let b := changeLevel (Nat.dvd_mul_left r q) ψ
  have ha : a.conductor = q := (conductor_changeLevel _ _).trans hx
  have hb : b.conductor = r := (conductor_changeLevel _ _).trans hy
  have h := conductor_coprime a b (by rwa [ha,hb])
  have h' := conductor_coprime b a (by rw [ha,hb]; exact hc.symm)
  rw [ha] at h
  rw [hb, mul_comm b a] at h'
  exact Nat.dvd_antisymm (conductor_dvd_level _) (hc.mul_dvd_of_dvd_of_dvd h h')

theorem joint_cancel [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (he : joint χ ψ⁻¹ = 1) :
    changeLevel (Nat.dvd_mul_right q r) χ = changeLevel (Nat.dvd_mul_left r q) ψ ∧
      χ.conductor = ψ.conductor := by
  rw [joint, map_inv, mul_inv_eq_one] at he
  refine ⟨he, ?_⟩
  simpa only [conductor_changeLevel] using congrArg conductor he

theorem diagonal (u v : Twist ℓ) : joint u.η v.η⁻¹ = 1 ↔ u = v := by
  constructor
  · intro he
    have h := joint_cancel he
    have e : u.q = v.q := (isPrimitive_def _ |>.mp u.prim).symm.trans (h.2.trans v.prim)
    rcases u with ⟨q,hq,χ,hx,hc⟩
    rcases v with ⟨r,hr,ψ,hy,hd⟩
    change q = r at e
    subst r
    have heq : χ = ψ := changeLevel_injective (Nat.dvd_mul_right q q) h.1
    subst ψ
    rfl
  · rintro rfl
    rw [joint, map_inv, mul_inv_cancel]

theorem mixed_ne (Q : Quadratic ℓ) (u v : Twist ℓ) :
    joint Q.χ (joint u.η v.η⁻¹) ≠ 1 := by
  intro he
  let a := joint u.η v.η⁻¹
  have he' : joint Q.χ (a⁻¹)⁻¹ = 1 := by rwa [inv_inv]
  have hc := (joint_cancel he').2
  rw [conductor_inv, show Q.χ.conductor = ℓ.val from Q.prim] at hc
  have h : ℓ.val ∣ u.q * v.q := hc ▸ a.conductor_dvd_level
  exact (ℓ.property.coprime_iff_not_dvd.mp (u.cop.symm.mul_right v.cop.symm)) h

end TruthMines.Results.PositiveTwists
