import CasselsBarH2InvariantScratch
import CasselsCyclicCarryScratch

open CategoryTheory Rep groupCohomology
open CasselsBarH2InvariantScratch CasselsCyclicCarryScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBarH2CarryClassScratch

variable {G : Type} [Group G] (A : Rep ℤ G) {n : ℕ} [NeZero n]
variable (q : G →* Multiplicative (ZMod n)) (a : A) (ha : ∀ s, A.ρ s a = a)

/-- The explicit normalized carry cocycle on the specified exponent
coordinate, with the fixed coefficient a. -/
def carryCocycle : cocycles₂ A :=
  ⟨fun t => exponentCarry (q t.1).toAdd (q t.2).toAdd • a,
    (mem_cocycles₂_iff _).2 (fun s t u => by
      simp only [map_mul,map_zsmul,ha,← add_zsmul]
      exact congrArg (· • a) (exponentCarry_cocycle (q s).toAdd (q t).toAdd (q u).toAdd))⟩

variable (g : G) (hq : q g = Multiplicative.ofAdd (1 : ZMod n))
variable (ord : A →+ ℤ) (ho : ord a = 1)

include hq ho in
theorem carryCocycle_barOrderSum :
    barOrderSum A g n ord (carryCocycle A q a ha) = ((1 : ZMod n).val : ℤ) := by
  have hpow (j : ℕ) : (q (g^j)).toAdd = (j : ZMod n) := by
    rw [map_pow,hq]
    change j • (1 : ZMod n) = _
    simp
  have h (j : ℕ) : ord (carryCocycle A q a ha (g^j,g)) =
      exponentCarry (j : ZMod n) 1 := by
    change ord (exponentCarry (q (g^j)).toAdd (q g).toAdd • a) = _
    rw [map_zsmul,ho,hpow,hq,zsmul_one]
    rfl
  change (∑ j ∈ Finset.range n, ord (carryCocycle A q a ha (g^j,g))) = _
  simp only [h,exponentCarry_sum]

variable (hg : g^n = 1) (hi : ∀ s x, ord (A.ρ s x) = ord x)

include hq ho in
theorem barH2Valuation_of_carry :
    barH2Valuation A g n hg ord hi (H2π A (carryCocycle A q a ha)) = 1 := by
  rw [barH2Valuation_on_cocycle,carryCocycle_barOrderSum A q a ha g hq ord ho,Int.cast_natCast]
  exact ZMod.natCast_zmod_val (1 : ZMod n)

include hq ho in
theorem barH2Invariant_of_carry :
    barH2Invariant A g n hg ord hi (H2π A (carryCocycle A q a ha)) =
      rationalClass ((1 : ℚ) / (n : ℚ)) := by
  change finiteInvariantIntoRationalModIntegers _
    (barH2Valuation A g n hg ord hi (H2π A (carryCocycle A q a ha))) = _
  rw [barH2Valuation_of_carry A q a ha g hq ord ho hg hi]
  simpa only [Int.cast_one] using finiteInvariantIntoRationalModIntegers_intCast n 1

include hq ho ha in
theorem barH2Valuation_surjective :
    Function.Surjective (barH2Valuation A g n hg ord hi) := by
  intro x
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
  refine ⟨j • H2π A (carryCocycle A q a ha),?_⟩
  rw [map_zsmul,barH2Valuation_of_carry A q a ha g hq ord ho hg hi,zsmul_one]

include hq ho ha in
theorem barH2Valuation_bijective (hcard : Nat.card (H2 A) = n) :
    Function.Bijective (barH2Valuation A g n hg ord hi) := by
  let : Finite (H2 A) := Nat.finite_of_card_ne_zero (hcard ▸ NeZero.ne n)
  exact (barH2Valuation_surjective A q a ha g hq ord ho hg hi).bijective_of_nat_card_le
    (by rw [Nat.card_zmod,hcard])

#print axioms barH2Invariant_of_carry
#print axioms barH2Valuation_bijective

end CasselsBarH2CarryClassScratch
