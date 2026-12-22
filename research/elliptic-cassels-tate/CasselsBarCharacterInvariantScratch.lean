import CasselsBarH2InvariantScratch
import CasselsBrauerBocksteinScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBarCharacterInvariantScratch

open CategoryTheory Rep groupCohomology
open CasselsRationalCircleTorsionScratch CasselsBarH2InvariantScratch
open CasselsBrauerBocksteinScratch CasselsCyclicBarNormScratch
open scoped BigOperators

variable {G : Type} [Group G]

private theorem integer_lift_carry (χ : G →* Multiplicative rationalModIntegers) :
    ∃ l : G → ℚ, (∀ g, rationalClass (l g) = (χ g).toAdd) ∧
      ∃ c : G × G → ℤ, ∀ g h, (c (g,h) : ℚ) = l h - l (g*h) + l g := by
  have hx (g : G) : ∃ r, rationalClass r = (χ g).toAdd :=
    QuotientAddGroup.mk'_surjective _ _
  choose l hl using hx
  have hc (q : G × G) : ∃ z : ℤ, (z : ℚ) = l q.2 - l (q.1*q.2) + l q.1 := by
    have he : rationalClass (l q.2 - l (q.1*q.2) + l q.1) = 0 := by
      rw [map_add,map_sub,hl,hl,hl,map_mul]
      change (χ q.2).toAdd - ((χ q.1).toAdd + (χ q.2).toAdd) + (χ q.1).toAdd = 0
      abel
    simpa only [zsmul_one] using
      (AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 he))
  choose c hC using hc
  exact ⟨l,hl,c,fun g h => hC (g,h)⟩

/-- On a Frobenius chart the true Bockstein class of any character
has invariant given by the valuation times the character value at the
arithmetic generator. Faithfulness, residue characteristic, and a
pre-computed exponent of the character are not hypotheses. -/
theorem barH2Invariant_of_character (A : Rep ℤ G) (g : G) (n : ℕ) [NeZero n]
    (hg : g^n = 1) (ord : A →+ ℤ) (hi : ∀ s x, ord (A.ρ s x) = ord x)
    (a : A) (ha : ∀ s, A.ρ s a = a) (χ : G →* Multiplicative rationalModIntegers) :
    barH2Invariant A g n hg ord hi (characterBrauer G A a ha χ).toAdd =
      ord a • (χ g).toAdd := by
  obtain ⟨l,hl,c,hc⟩ := integer_lift_carry χ
  obtain ⟨d,hd,hD⟩ := characterBoundary_from_carry G χ l hl c hc
  let φ := invariantScalar G A a ha
  let b : cocycles₂ A := mapCocycles₂ (MonoidHom.id G) φ d
  have hb : (characterBrauer G A a ha χ).toAdd = H2π A b := by
    change groupCohomology.map (MonoidHom.id G) φ 2 (characterBoundary G χ).toAdd = _
    rw [hD]
    exact H2π_comp_map_apply _ _ d
  have hEval (j : ℕ) : b (g^j,g) = (show ℤ from d (g^j,g)) • a := by
    change φ.hom (d (g^j,g)) = _
    change LinearMap.toSpanSingleton ℤ A a (d (g^j,g)) = _
    simp only [LinearMap.toSpanSingleton_apply]
    exact int_smul_eq_zsmul A.hV2 (d (g^j,g)) a
  have hgrowth (j : ℕ) :
      (ord (b (g^j,g)) : ℚ) = (l g - l (g^(j+1)) + l (g^j)) * (ord a : ℚ) := by
    rw [hEval,map_zsmul,zsmul_eq_mul,Int.cast_mul]
    have hD' : (show ℤ from d (g^j,g)) = c (g^j,g) := hd _ _
    rw [hD']
    simpa only [Int.cast_id,id_def,pow_succ] using
      congrArg (fun z : ℚ => z * (ord a : ℚ)) (hc (g^j) g)
  rw [hb,barH2Invariant_on_cocycle,← hl,← map_zsmul]
  apply congrArg rationalClass
  change ((↑(∑ j ∈ Finset.range n,ord (b (g^j,g))) : ℚ) / (n : ℚ)) = ord a • l g
  simp only [Int.cast_sum,hgrowth,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [sum_shift_period (fun j => l (g^j)) n (by rw [hg,pow_zero]),sub_add_cancel]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,zsmul_eq_mul]
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

#print axioms barH2Invariant_of_character

end CasselsBarCharacterInvariantScratch
