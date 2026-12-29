module

public import TruthMines.Results.SquarefulTriples.Reflection

/-!
# Canonical representatives of projective directions
-/

@[expose] public section

namespace SquarefulTriples

abbrev Dir := ℤ × ℤ

def Canonical (w : Dir) : Prop :=
  IsCoprime w.1 w.2 ∧ (0 < w.1 ∨ w.1 = 0 ∧ 0 < w.2)

variable {u v : Dir}

lemma Canonical.nonzero (h : Canonical u) : ¬(u.1 = 0 ∧ u.2 = 0) := by
  have := h.2
  omega

lemma Canonical.factor (hu : Canonical u) (h : u.1*v.2 = u.2*v.1) :
    ∃ k : ℤ, v.1 = k*u.1 ∧ v.2 = k*u.2 := by
  obtain ⟨a,b,he⟩ := hu.1
  refine ⟨a*v.1+b*v.2,?_,?_⟩
  · linear_combination -v.1 * he - b * h
  · linear_combination -v.2 * he + a * h

lemma Canonical.unique (hu : Canonical u) (hv : Canonical v) (h : u.1*v.2 = u.2*v.1) :
    u = v := by
  obtain ⟨k,hx,hy⟩ := hu.factor h
  have hk : 0 < k := by
    rcases hu.2 with h₁|⟨h₁,h₂⟩
    · rcases hv.2 with h₃|⟨h₃,h₄⟩
      · exact pos_of_mul_pos_left (hx ▸ h₃) h₁.le
      · have : k = 0 := (mul_eq_zero.mp (hx.symm.trans h₃)).resolve_right h₁.ne'
        rw [this,zero_mul] at hy
        omega
    · rw [h₁,mul_zero] at hx
      have h₃ := hv.2
      have h₄ : 0 < v.2 := by omega
      exact pos_of_mul_pos_left (hy ▸ h₄) h₂.le
  obtain ⟨a,b,he⟩ := hv.1
  have hd : k ∣ 1 := ⟨a*u.1+b*u.2,by rw [← he,hx,hy]; ring⟩
  have hk' : k = 1 := by have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd; omega
  rw [hk',one_mul] at hx hy
  exact Prod.ext hx.symm hy.symm

lemma canonical_direction (hu : ¬(u.1 = 0 ∧ u.2 = 0)) :
    ∃ v : Dir, Canonical v ∧ ∃ k : ℤ, k ≠ 0 ∧ u.1 = k*v.1 ∧ u.2 = k*v.2 := by
  let d := Int.gcd u.1 u.2
  have hd : d ≠ 0 := mt Int.gcd_eq_zero_iff.mp hu
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left u.1 u.2
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right u.1 u.2
  change u.1 = (d : ℤ)*x at hx
  change u.2 = (d : ℤ)*y at hy
  have h : IsCoprime x y := by
    rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one,← Int.gcd_eq_natAbs]
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
    have he : Int.gcd u.1 u.2 = d := rfl
    rw [hx,hy,Int.gcd_mul_left,Int.natAbs_natCast] at he
    rw [he,mul_one]
  by_cases hp : 0 < x ∨ x = 0 ∧ 0 < y
  · exact ⟨(x,y),⟨h,hp⟩,d,by exact_mod_cast hd,hx,hy⟩
  · have hn : ¬(x = 0 ∧ y = 0) := by
      rintro ⟨rfl,rfl⟩
      exact hu ⟨by simpa using hx,by simpa using hy⟩
    refine ⟨(-x,-y),⟨?_,?_⟩,-(d : ℤ),by simp [hd],?_,?_⟩
    · simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_neg] using h
    · dsimp; omega
    · simpa using hx
    · simpa using hy

end SquarefulTriples
