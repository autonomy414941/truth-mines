import CasselsBarH2InvariantScratch
import CasselsBarRestrictionSumScratch

open CategoryTheory Rep groupCohomology
open CasselsBarH2InvariantScratch CasselsBarRestrictionSumScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBarH2RestrictionScratch

variable {G H : Type} [Group G] [Group H] {A : Rep ℤ G} {B : Rep ℤ H}
variable (q : H →* G) (φ : res q A ⟶ B) (g : G) (k : H)
variable (e f r n : ℕ) [NeZero f] [NeZero r] [NeZero n]
variable (hn : n = f*r) (hq : q k = g^f) (hg : g^n = 1) (hk : k^r = 1)
variable (oA : A →+ ℤ) (oB : B →+ ℤ)
variable (hiA : ∀ s x, oA (A.ρ s x) = oA x) (hiB : ∀ s x, oB (B.ρ s x) = oB x)
variable (hord : ∀ x : A, oB (φ.hom x) = (e : ℤ) * oA x)

include hn hq hord in
/-- On the native bar invariant, restriction to a cyclic subgroup of
index f with valuation scaling e scales the rational class by e*f. The
integral error in the raw bar coordinate is discarded, not set to zero. -/
theorem barH2Invariant_restriction (a : H2 A) :
    barH2Invariant B k r hk oB hiB (groupCohomology.map q φ 2 a) =
      (e*f) • barH2Invariant A g n hg oA hiA a := by
  subst n
  induction a using H2_induction_on with
  | _ c =>
    rw [H2π_comp_map_apply,barH2Invariant_on_cocycle,barH2Invariant_on_cocycle]
    let u (s t : G) : ℤ := oA (c.val (s,t))
    have hc (s t v : G) : u (s*t) v + u s t = u t v + u s (t*v) := by
      have h := (mem_cocycles₂_iff _).1 c.prop s t v
      simpa only [u,map_add,hiA] using congrArg oA h
    let w := ∑ j ∈ Finset.range r, u (g^(f*j)) (g^f)
    let z := ∑ j ∈ Finset.range (f*r), u (g^j) g
    let d := (∑ j ∈ Finset.range f, u (g^j) g) - u 1 1
    have hrest : barOrderSum B k r oB (mapCocycles₂ q φ c) = (e : ℤ) * w := by
      change (∑ j ∈ Finset.range r, oB (mapCocycles₂ q φ c (k^j,k))) = _
      change (∑ j ∈ Finset.range r, oB (mapCocycles₂ q φ c (k^j,k))) =
        (e : ℤ) * ∑ j ∈ Finset.range r, u (g^(f*j)) (g^f)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change oB (φ.hom (c (q (k^j),q k))) = _
      rw [hord,map_pow,hq,← pow_mul]
      rfl
    have hwz : w = z - (r : ℤ)*d := bar_restriction_sum g f r u hc
    change rationalClass ((barOrderSum B k r oB (mapCocycles₂ q φ c) : ℚ) / (r : ℚ)) =
      (e*f) • rationalClass ((z : ℚ) / (f*r : ℕ))
    rw [hrest,Int.cast_mul,Int.cast_natCast]
    exact rational_restriction_scale z w d e f r (NeZero.ne f) (NeZero.ne r) hwz

#print axioms barH2Invariant_restriction

end CasselsBarH2RestrictionScratch
