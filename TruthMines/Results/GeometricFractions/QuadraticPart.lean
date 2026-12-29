module

public import TruthMines.Results.GeometricFractions.Initial
public import TruthMines.Results.GeometricFractions.Reflection

/-!
# Why all quadratic terms at the origin must vanish

Both sections yield scalar multiples of the next prime relation. The
first multiplier cannot vanish at T = 0 because the affine part of the
zeroth section has a nonzero slope. Reflect proportionality through the
projective change and compare the terms of total degree two.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {I K : Type} [Field K] [Fintype I] [Infinite K] {o : Orbit I K}
    {n : ℕ} {P Q : Form I K} {d : I → ℕ} {i : I}

def Flat (P : Form I K) := ∀ s, weight s = 2 → (start P).coeff s = 0

def Link (o : Orbit I K) (n : ℕ) (d : I → ℕ) (P Q : Form I K) :=
  ∃ c : K, c ≠ 0 ∧ start (o.transfer n 0 d P) = C c * start Q

theorem Orbit.flat_link (ht : Tight o.y d) (hp : Regular o d n P)
    (hq : Regular o d (n+1) Q) (hi : 0 < d i) :
    Flat P ∧ Link o n d P Q := by
  have hn := o.pos n
  let f := Polynomial.evalRingHom (0 : K)
  have ha (j : I) : ((o.A n j).map f).det ≠ 0 := by simp [A]
  have hp' (r : ℕ) := pieces_box hn r true hp.1.2.2
  have hm (r : ℕ) (hr : r < o.q n) :
      ∃ c : K, start (o.transfer n r d P) = C c * start Q := by
    obtain ⟨c,hc⟩ := ht.factor _ _ hq.1 hq.2.1 _ (o.transfer_box n r hp.1.2.2)
      (transfer_zero hp.1 hr)
    exact ⟨_,by rw [hc,start_multiple]⟩
  obtain ⟨b,hb⟩ := hm 0 hn
  obtain ⟨c,hc⟩ := hm 1 (o.grow n)
  have hne : b ≠ 0 := by
    intro he
    have hh := pull_reflect f (o.A n) ha (hp' 0) (hp' 0) (b := 1) (c := 0)
      (by change C _ * start (o.transfer n 0 d P) = _; simp [hb,he])
    change C (1 : K) * start (pieces _ _ _ P) = C 0 * _ at hh
    rw [map_one,one_mul,map_zero,zero_mul] at hh
    have heq := congrArg (fun R : MvPolynomial I K => R.coeff (Finsupp.single i 1)) hh
    apply hp.2.2 i hi
    simpa [initial_section hn,tip] using heq
  refine ⟨?_,b,hne,hb⟩
  intro s hs
  have hh := pull_reflect f (o.A n) ha (hp' 1) (hp' 0) (b := b) (c := c) (by
    change C b * start (o.transfer n 1 d P) = C c * start (o.transfer n 0 d P)
    rw [hb,hc,mul_left_comm])
  change C b * start (pieces _ _ _ P) = C c * start (pieces _ _ _ P) at hh
  have he := congrArg (fun R : MvPolynomial I K => R.coeff s) hh
  simpa [coeff_C_mul,initial_section hn,hs,hne,start_coeff] using he

theorem Track.flat_link (s : Track o d) (hi : 0 < d i) :
    ∀ᶠ n in atTop, Flat (s.p n) ∧ Link o n d (s.p n) (s.p (n+1)) := by
  filter_upwards [s.regular,(tendsto_add_atTop_nat 1).eventually s.regular] with n hx hy
  exact Orbit.flat_link s.tight hx hy hi

end TruthMines.GeometricFractions
