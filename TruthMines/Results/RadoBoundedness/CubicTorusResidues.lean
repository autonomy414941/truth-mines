module

public import Mathlib.Algebra.Field.ZMod
public import TruthMines.Results.RadoBoundedness.CubicTorusSeparation

/-!
# Cubic rotation of residues

For a root of `L²+L+1`, multiplication by `L` rotates the pair of residues
`(r,L*r)`. All triangle edge normals have quadratic norm dividing 42,
so residues avoid the edges at primes exceeding seven.
-/

public section

set_option autoImplicit false

namespace TruthMines.RadoBoundedness.CubicTorus

private theorem norms : ∀ d : Fin 9,
    let D := direction ⟨d.val+2,by omega⟩
    D.1^2-D.1*D.2+D.2^2 ∣ (42 : ℤ) := by decide

private theorem prime_ne_42 {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    (42 : ZMod p) ≠ 0 := by
  intro hh
  have hd : p ∣ 6*7 := (ZMod.natCast_eq_zero_iff 42 p).mp (by simpa using hh)
  rcases hp.dvd_mul.mp hd with hd | hd
  · have := Nat.le_of_dvd (by decide : 0 < 6) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) hd
    omega

private theorem off_edges {p : ℕ} [Fact p.Prime] (hp : 7 < p) {L r : ZMod p}
    (hL : L^2+L+1 = 0) (hr : r ≠ 0) (d : Fin 9) (k : ℤ) :
    42 * dot (direction ⟨d.val+2,by omega⟩) (r.val,(L*r).val) ≠ k*p := by
  let D := direction ⟨d.val+2,by omega⟩
  let A : ZMod p := D.1
  let B : ZMod p := D.2
  intro heq
  have hc := congrArg (Int.cast : ℤ → ZMod p) heq
  change (↑(42*(D.1*(r.val : ℤ)+D.2*((L*r).val : ℤ))) : ZMod p) = ↑(k*(p : ℤ)) at hc
  push_cast at hc
  simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero] at hc
  have h42 := prime_ne_42 (Fact.out : p.Prime) hp
  have hAB : (A+B*L)*r = 0 := by
    dsimp [A,B]
    rw [add_mul, mul_assoc]
    exact (mul_eq_zero.mp hc).resolve_left h42
  have lin := (mul_eq_zero.mp hAB).resolve_right hr
  have norm : A^2-A*B+B^2 = 0 := by
    linear_combination (A-B-B*L)*lin + B^2*hL
  obtain ⟨z,hz⟩ := norms d
  have hz' := congrArg (Int.cast : ℤ → ZMod p) hz
  change (↑(42 : ℤ) : ZMod p) = ↑((D.1^2-D.1*D.2+D.2^2)*z) at hz'
  push_cast at hz'
  change (42 : ZMod p) = (A^2-A*B+B^2)*(z : ZMod p) at hz'
  exact h42 (by simpa [norm] using hz')

private def Represents {p : ℕ} (L r : ZMod p) (c : Fin 9) : Prop :=
  ∃ u : Fin 4, ∃ X : Point, Slabs (slot c u) p X ∧
    (X.1 : ZMod p) = r ∧ (X.2 : ZMod p) = L*r ∧ (r ≠ 0 → slot c u ≠ 24)

private theorem rep_exists {p : ℕ} [Fact p.Prime] (hp : 7 < p) {L : ZMod p}
    (hL : L^2+L+1 = 0) (r : ZMod p) (hr : r ≠ 0) : ∃ c, Represents L r c := by
  have hL0 : L ≠ 0 := by rintro rfl; simp at hL
  have pos (x : ZMod p) (hn : x ≠ 0) : 0 < (x.val : ℤ) ∧ (x.val : ℤ) < p := by
    have ha : x.val ≠ 0 := by
      intro h
      apply hn
      rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]
    exact ⟨by omega, by exact_mod_cast x.val_lt⟩
  obtain ⟨c,j,s,t,hj,h⟩ := cover (pos r hr) (pos (L*r) (mul_ne_zero hL0 hr))
    (off_edges hp hL hr)
  refine ⟨c,j,(r.val+s*(p : ℤ),(L*r).val+t*(p : ℤ)),h,?_,?_,fun _ => by omega⟩ <;>
    simp

private theorem rep_zero {p : ℕ} (L : ZMod p) (c : Fin 9) : Represents L 0 c := by
  have h : ∀ c : Fin 9, slot c 3 = 24 := by decide
  refine ⟨3,(0,0),?_,by simp,by simp,by simp⟩
  rw [h]
  exact slabs_zero _

/-- A nine-colouring of nonzero residues excludes every nontrivial zero-padded
monochromatic solution of the cubic rotation equation. -/
theorem angular {p : ℕ} (hp : p.Prime) (hlarge : 7 < p) {L : ZMod p}
    (hL : L^2+L+1 = 0) :
    ∃ f : ZMod p → Fin 9, ∀ c : Fin 9, ∀ x y z : ZMod p,
      (x = 0 ∨ f x = c) → (y = 0 ∨ f y = c) → (z = 0 ∨ f z = c) →
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → x+y ≠ L*z := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let f (r : ZMod p) : Fin 9 := if h : r = 0 then 0 else (rep_exists hlarge hL r h).choose
  refine ⟨f,fun c x y z hx hy hz hn heq => ?_⟩
  have rep (r : ZMod p) (h : r = 0 ∨ f r = c) : Represents L r c := by
    by_cases hr : r = 0
    · subst r
      exact rep_zero L c
    · rw [← h.resolve_left hr]
      simpa [f,hr] using (rep_exists hlarge hL r hr).choose_spec
  obtain ⟨u,X,hsx,xx,xy,nx⟩ := rep x hx
  obtain ⟨v,Y,hsy,yx,yy,ny⟩ := rep y hy
  obtain ⟨w,Z,hsz,zx,zy,nz⟩ := rep z hz
  have div1 : (p : ℤ) ∣ X.1+Y.1-Z.2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [xx,yx,zy,heq]
    ring
  have div2 : (p : ℤ) ∣ X.2+Y.2+Z.1+Z.2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [xy,yy,zx,zy]
    linear_combination L*heq+z*hL
  obtain ⟨s,hs⟩ := div1
  obtain ⟨t,ht⟩ := div2
  exact excludes c u v w (by exact_mod_cast hp.pos) hsx hsy hsz
    (hn.imp nx (Or.imp ny nz)) hs ht

end TruthMines.RadoBoundedness.CubicTorus
