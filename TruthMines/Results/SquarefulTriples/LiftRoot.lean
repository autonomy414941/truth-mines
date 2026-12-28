module

public import TruthMines.Results.SquarefulTriples.RootCRT

/-!
# Lifting a nonzero square root to the cube of an odd prime

If e = x² - n and t = 1/(2x), the expression x - et - e²t³ is
an exact square root when e³ = 0. This permits working entirely in the
finite residue rings, with no passage to a completion.
-/

@[expose] public noncomputable section

namespace SquarefulTriples.Lift

variable {p : ℕ} {n : ℤ}

def proj (p : ℕ) : ZMod (p^3) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ (by decide : 3 ≠ 0)) _

lemma unit {x : ZMod (p^3)} (hp : p.Prime) (hx : proj p x ≠ 0) : IsUnit x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr hx

lemma cube_zero {x : ZMod (p^3)} (hx : proj p x = 0) : x^3 = 0 := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [← Int.cast_pow,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
  exact pow_dvd_pow_of_dvd hx _

lemma derivative (hp : p.Prime) (ho : p ≠ 2) (hn : ¬(p : ℤ) ∣ n)
    {x : ZMod (p^3)} (hx : (proj p x)^2 = n) :
    proj p x + proj p x ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (fun he => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he))
    exact_mod_cast this
  have hne : proj p x ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hx
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx.symm)
  rw [← two_mul]
  exact mul_ne_zero h2 hne

def reduceRoot (x : SquareRoots (p^3) n) : SquareRoots p n :=
  ⟨proj p x.1,by rw [← map_pow,x.2,map_intCast]⟩

lemma injective (hp : p.Prime) (ho : p ≠ 2) (hn : ¬(p : ℤ) ∣ n) :
    Function.Injective (reduceRoot (p := p) (n := n)) := by
  intro x y he
  have hr : proj p x.1 = proj p y.1 := congrArg Subtype.val he
  have hu : IsUnit (x.1+y.1) := by
    apply unit hp
    rw [map_add,← hr]
    exact derivative hp ho hn (reduceRoot x).2
  apply Subtype.ext
  apply hu.mul_left_cancel
  linear_combination x.2 - y.2

private lemma improve {R : Type*} [CommRing R] {x n t : R} (ht : 2*x*t = 1)
    (he : (x^2-n)^3 = 0) : (x-(x^2-n)*t-(x^2-n)^2*t^3)^2 = n := by
  linear_combination (2*t^4+(x^2-n)*t^6)*he - ((x^2-n)+(x^2-n)^2*t^2)*ht

lemma surjective (hp : p.Prime) (ho : p ≠ 2) (hn : ¬(p : ℤ) ∣ n) :
    Function.Surjective (reduceRoot (p := p) (n := n)) := by
  rintro ⟨y,hy⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective y
  let x : ZMod (p^3) := a
  have hr : proj p x = (a : ZMod p) := map_intCast _ _
  have hx : (proj p x)^2 = n := by rwa [hr]
  have hu : IsUnit (2*x) := by
    apply unit hp
    rw [two_mul,map_add]
    exact derivative hp ho hn hx
  let t := (2*x)⁻¹
  have h0 : proj p (x^2-n) = 0 := by rw [map_sub,map_pow,hx,map_intCast,sub_self]
  have ht : 2*x*t = 1 := ZMod.mul_inv_of_unit _ hu
  refine ⟨⟨_,improve ht (cube_zero h0)⟩,Subtype.ext ?_⟩
  change proj p (x-(x^2-n)*t-(x^2-n)^2*t^3) = (a : ZMod p)
  rw [map_sub,map_sub,map_mul,h0,zero_mul,sub_zero,map_mul,map_pow,h0,
    zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,hr]

theorem card (hp : p.Prime) (ho : p ≠ 2) (hn : ¬(p : ℤ) ∣ n) :
    rootCount (p^3) n = rootCount p n :=
  Nat.card_congr (Equiv.ofBijective reduceRoot ⟨injective hp ho hn,surjective hp ho hn⟩)

end SquarefulTriples.Lift
