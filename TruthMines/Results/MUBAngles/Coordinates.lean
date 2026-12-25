module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Multiplicity

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

/-- A rational point on the unit circle, rotated by an arbitrary root of unity.
The point and the rotation are allowed to depend on the triangle. -/
def RationalRotation (z : ℂ) : Prop :=
  ∃ (w : ℂ) (s t : ℚ), IsOfFinOrder w ∧ s^2+t^2 = 1 ∧ z = w * ((s : ℂ) + t * Complex.I)

private lemma odd_denominator {s t : ℚ} (h : s^2+t^2 = 1) :
    ∃ (m : ℕ) (a c : ℤ), Odd m ∧ (m : ℚ)*s = a ∧ (m : ℚ)*t = c := by
  classical
  let P := fun n : ℕ => 0 < n ∧ ∃ a c : ℤ, (n : ℚ) * s = a ∧ (n : ℚ)*t = c
  have he : ∃ n, P n := by
    refine ⟨s.den*t.den, Nat.mul_pos s.den_pos t.den_pos,
      t.den * s.num, s.den * t.num, ?_, ?_⟩
    · push_cast
      rw [mul_comm (s.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    · push_cast
      rw [mul_assoc, Rat.den_mul_eq_num]
  let m := Nat.find he
  obtain ⟨hm,a,c,ha,hc⟩ := show P m from Nat.find_spec he
  refine ⟨m,a,c,?_,ha,hc⟩
  have hs : a^2 + c^2 = (m : ℤ)^2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← ha, ← hc, mul_pow, mul_pow, ← mul_add, h, mul_one]
  rw [Nat.odd_iff]
  by_contra hn
  have h₁ := Int.sq_emod_four a
  have h₂ := Int.sq_emod_four c
  have h₃ := Int.sq_emod_four (m : ℤ)
  obtain ⟨b,hb⟩ := (show (2 : ℤ) ∣ a by omega)
  obtain ⟨d,hd⟩ := (show (2 : ℤ) ∣ c by omega)
  have he' : (m : ℚ) = 2 * ((m/2 : ℕ) : ℚ) := by
    exact_mod_cast (show m = 2 * (m/2) by omega)
  rw [he', hb, Int.cast_mul, Int.cast_ofNat] at ha
  rw [he', hd, Int.cast_mul, Int.cast_ofNat] at hc
  have hx : P (m/2) := by
    refine ⟨by omega,b,d,?_,?_⟩
    · linear_combination ha / 2
    · linear_combination hc / 2
  have hle : m ≤ m/2 := Nat.find_min' he hx
  omega

private lemma scaled_coordinates {s t : ℚ} (h : s^2+t^2 = 1) :
    ∃ n : ℕ, Odd n ∧ ∀ m : ℕ, n ∣ m → ∃ a c : ℤ, a^2+c^2 = (m : ℤ)^2 ∧
      (m : ℂ) * ((s : ℂ) + t * Complex.I) = a + c * Complex.I := by
  obtain ⟨n,a,c,hn,ha,hc⟩ := odd_denominator h
  refine ⟨n,hn,?_⟩
  rintro _ ⟨k,rfl⟩
  have h₁ : ((n*k : ℕ) : ℚ)*s = ((k*a : ℤ) : ℚ) := by
    push_cast
    rw [mul_comm (n : ℚ), mul_assoc, ha]
  have h₂ : ((n*k : ℕ) : ℚ)*t = ((k*c : ℤ) : ℚ) := by
    push_cast
    rw [mul_comm (n : ℚ), mul_assoc, hc]
  refine ⟨k*a,k*c,?_,?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ← h₁,
      ← h₂, mul_pow, mul_pow, ← mul_add, h, mul_one]
  · rw [mul_add, ← mul_assoc, show ((n*k : ℕ) : ℂ) * s = ((k*a : ℤ) : ℂ) by
      exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) h₁,
      show ((n*k : ℕ) : ℂ) * t = ((k*c : ℤ) : ℂ) by
      exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) h₂]


variable {X : Type*} {K : Type*} [Field K]

/-- A common power and an odd common denominator, with integral coordinates
for each rational point and zero permitted for missing edges. -/
structure Factors (N m : ℕ) (I : K) (b : X → X → K) where
  root : X → X → K
  a : X → X → ℤ
  c : X → X → ℤ
  i_sq : I^2 = -1
  odd : Odd m
  torsion : ∀ i j, root i j = 0 ∨ root i j ^ N = 1
  pythagoras : ∀ i j, a i j ^ 2 + c i j ^ 2 = (m : ℤ)^2
  factor : ∀ i j, (m : K) * b i j = root i j * (a i j + c i j * I)

private theorem local_data {z : ℂ} (h : z = 0 ∨ RationalRotation z) :
    ∃ (l n : ℕ), 0 < l ∧ Odd n ∧ ∀ N m : ℕ, l ∣ N → n ∣ m →
    ∃ (w : ℂ) (a c : ℤ), (w = 0 ∨ w^N = 1) ∧ a^2+c^2 = (m : ℤ)^2 ∧
      (m : ℂ)*z = w * (a+c*Complex.I) := by
  rcases h with rfl|⟨w,s,t,hw,ht,rfl⟩
  · exact ⟨1,1,Nat.one_pos,odd_one,fun _ m _ _ => ⟨0,m,0,.inl rfl,by simp,by simp⟩⟩
  obtain ⟨l,hl,he⟩ := hw.exists_pow_eq_one
  obtain ⟨n,hn,hs⟩ := scaled_coordinates ht
  refine ⟨l,n,hl,hn,?_⟩
  rintro _ m ⟨k,rfl⟩ hm
  obtain ⟨a,c,hac,h'⟩ := hs m hm
  exact ⟨w,a,c,.inr (by rw [pow_mul, he, one_pow]),hac,by rw [mul_left_comm,h']⟩

private theorem odd_product {Y : Type*} (n : Y → ℕ) (hn : ∀ y, Odd (n y)) (s : Finset Y) :
    Odd (∏ y ∈ s, n y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih => rw [Finset.prod_insert hy]; exact (hn y).mul ih

theorem common_factors [Fintype X] (b : X → X → ℂ)
    (h : ∀ i j, b i j = 0 ∨ RationalRotation (b i j)) :
    ∃ N m, 0 < N ∧ 24 ∣ N ∧ Nonempty (Factors N m Complex.I b) := by
  choose l n hl hn ht using fun p : X × X => local_data (h p.1 p.2)
  let N := 24 * ∏ p, l p
  let m := ∏ p, n p
  have he (p : X × X) := ht p N m
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem l (Finset.mem_univ _)) _)
    (Finset.dvd_prod_of_mem n (Finset.mem_univ _))
  choose w a c hw hac hs using he
  exact ⟨N,m,Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => hl i),dvd_mul_right _ _,
    ⟨⟨fun i j => w (i,j), fun i j => a (i,j), fun i j => c (i,j), Complex.I_sq,
      odd_product n hn _, fun i j => hw (i,j), fun i j => hac (i,j), fun i j => hs (i,j)⟩⟩⟩

end TruthMines.Results.MUBAngles
