import CasselsBarH2CarryClassScratch
import CasselsBrauerBocksteinScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicCarryNormKernelScratch

open CategoryTheory Rep groupCohomology
open CasselsCyclicBarNormScratch CasselsCyclicCarryScratch CasselsBarH2CarryClassScratch
open CasselsRationalCircleTorsionScratch CasselsBrauerBocksteinScratch
open scoped BigOperators

variable {G : Type} [Group G] (A : Rep ℤ G) {n : ℕ} [NeZero n]
variable (q : G →* Multiplicative (ZMod n)) (g : G) (hq : q g = Multiplicative.ofAdd 1)

include hq in
private theorem exponent_on_powers (j : ℕ) : (q (g^j)).toAdd = (j : ZMod n) := by
  rw [map_pow,hq]
  change j • (1 : ZMod n) = _
  simp

variable (a : A) (ha : ∀ s, A.ρ s a = a)

/-- The Bockstein cup scalar is the positive carry cocycle in the
actual finite exponent coordinate. -/
theorem characterBrauer_eq_carry :
    (characterBrauer G A a ha
      ((finiteInvariantIntoRationalModIntegers n).toMultiplicative.comp q)).toAdd =
      H2π A (carryCocycle A q a ha) := by
  let χ := (finiteInvariantIntoRationalModIntegers n).toMultiplicative.comp q
  let y (s : G) : ℚ := ((q s).toAdd.val : ℚ) / (n : ℚ)
  let d (p : G × G) : ℤ := exponentCarry (q p.1).toAdd (q p.2).toAdd
  have hY (s : G) : rationalClass (y s) = (χ s).toAdd := by
    have h := finiteInvariantIntoRationalModIntegers_intCast n ((q s).toAdd.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    exact h.symm
  have hD (s t : G) : (d (s,t) : ℚ) = y t - y (s*t) + y s := by
    let x := (q s).toAdd
    let w := (q t).toAdd
    have h : (n : ℚ) * (exponentCarry x w : ℚ) =
        (x.val : ℚ) + (w.val : ℚ) - ((x+w).val : ℚ) := by
      exact_mod_cast exponentCarry_scaled x w
    change (exponentCarry x w : ℚ) =
      (w.val : ℚ) / (n : ℚ) - ((q (s*t)).toAdd.val : ℚ) / (n : ℚ) +
        (x.val : ℚ) / (n : ℚ)
    rw [map_mul]
    change (exponentCarry x w : ℚ) =
      (w.val : ℚ) / (n : ℚ) - ((x+w).val : ℚ) / (n : ℚ) + (x.val : ℚ) / (n : ℚ)
    rw [← sub_div,← add_div,eq_div_iff (by exact_mod_cast NeZero.ne n)]
    exact ((mul_comm _ _).trans h).trans (by abel)
  obtain ⟨c,hc,hcClass⟩ := characterBoundary_from_carry G χ y hY d hD
  change groupCohomology.map (MonoidHom.id G) (invariantScalar G A a ha) 2
    (characterBoundary G χ).toAdd = _
  rw [hcClass,H2π_comp_map_apply]
  congr 1
  apply cocycles₂_ext
  intro s t
  change (invariantScalar G A a ha).hom (c (s,t)) = d (s,t) • a
  have he (j : ℤ) : (invariantScalar G A a ha).hom j = j • a := by
    change LinearMap.toSpanSingleton ℤ A a j = _
    exact int_smul_eq_zsmul A.hV2 j a
  rw [he,hc]

include hq in
private theorem carry_sum_norm_input (hn : 1 < n) :
    (∑ j ∈ Finset.range n, carryCocycle A q a ha (g^j,g)) = a := by
  calc
    _ = ∑ j ∈ Finset.range n, exponentCarry (j : ZMod n) 1 • a := by
      apply Finset.sum_congr rfl
      intro j _
      change exponentCarry (q (g^j)).toAdd (q g).toAdd • a = _
      rw [exponent_on_powers q g hq j,hq]
      rfl
    _ = ((∑ j ∈ Finset.range n, exponentCarry (j : ZMod n) 1) : ℤ) • a := by
      let f : ℤ →+ A :=
        { toFun := fun j => j • a
          map_zero' := zero_zsmul a
          map_add' := by intro j k; rw [add_zsmul] }
      exact (map_sum f (fun j : ℕ => exponentCarry (j : ZMod n) 1) (Finset.range n)).symm
    _ = a := by
      rw [exponentCarry_sum]
      have hv : (1 : ZMod n).val = 1 := by simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hn
      rw [hv]
      change (1 : ℤ) • a = a
      rw [one_zsmul]

include hq in
/-- The cyclic carry class is zero exactly when its scalar is a norm.
Both directions are given by cochains in the native bar complex, so
the kernel calculation does not assume a comparison theorem between
different choices of cyclic resolution. -/
theorem carry_class_zero_iff_norm (hg : g^n = 1) (hqInj : Function.Injective q) :
    H2π A (carryCocycle A q a ha) = 0 ↔
      ∃ y : A, (∑ j ∈ Finset.range n, A.ρ (g^j) y) = a := by
  constructor
  · intro hz
    by_cases hn : 1 < n
    · obtain ⟨b,hb⟩ := (H2π_eq_zero_iff _).1 hz
      have he (j : ℕ) : A.ρ (g^j) (b g) - b (g^(j+1)) + b (g^j) =
          carryCocycle A q a ha (g^j,g) := by
        rw [pow_succ]
        exact congrFun hb (g^j,g)
      refine ⟨b g,?_⟩
      have ht := bar_coboundary_norm (fun s => (A.ρ s).toAddMonoidHom) g hg b
      change (∑ j ∈ Finset.range n, (A.ρ (g^j) (b g) - b (g^(j+1)) + b (g^j))) =
        ∑ j ∈ Finset.range n, A.ρ (g^j) (b g) at ht
      rw [show (∑ j ∈ Finset.range n, (A.ρ (g^j) (b g) - b (g^(j+1)) + b (g^j))) =
          ∑ j ∈ Finset.range n, carryCocycle A q a ha (g^j,g) from
        Finset.sum_congr rfl (fun j _ => he j),carry_sum_norm_input A q g hq a ha hn] at ht
      exact ht.symm
    · have hN : n = 1 := by
        have h0 := NeZero.ne n
        omega
      refine ⟨a, ?_⟩
      simp [hN]
  · rintro ⟨y,hY⟩
    let P (k : ℕ) : A := ∑ j ∈ Finset.range k, A.ρ (g^j) y
    have hP (j k : ℕ) : P (j+k) = P j + A.ρ (g^j) (P k) := by
      dsimp only [P]
      rw [Finset.sum_range_add,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      rw [pow_add,map_mul]
      rfl
    have hPN : P n = a := hY
    have hBlocks (k : ℕ) : P (n*k) = k • a := by
      induction k with
      | zero => simp [P]
      | succ k ih =>
        rw [Nat.mul_succ,hP,ih,pow_mul,hg,one_pow,map_one,Module.End.one_apply,hPN,succ_nsmul]
    have hReduce (j : ℕ) : P j = P (j%n) + (j/n) • a := by
      calc
        _ = P (n*(j/n)+(j%n)) := congrArg P ((add_comm _ _).trans (Nat.mod_add_div j n)).symm
        _ = _ := by
          rw [hP,hBlocks,pow_mul,hg,one_pow,map_one,Module.End.one_apply,add_comm]
    have hExp (s : G) : g ^ (q s).toAdd.val = s := by
      apply hqInj
      apply Multiplicative.toAdd.injective
      rw [exponent_on_powers q g hq,ZMod.natCast_zmod_val]
    let b (s : G) : A := P (q s).toAdd.val
    apply (H2π_eq_zero_iff _).2
    refine ⟨b,funext fun ⟨s,t⟩ => ?_⟩
    let i := (q s).toAdd.val
    let j := (q t).toAdd.val
    have hMod : (q (s*t)).toAdd.val = (i+j)%n := by
      rw [map_mul]
      exact ZMod.val_add ..
    change A.ρ s (P j) - P (q (s*t)).toAdd.val + P i = (((i+j)/n : ℕ) : ℤ) • a
    rw [hMod,natCast_zsmul]
    have hEq : P i + A.ρ s (P j) = P ((i+j)%n) + ((i+j)/n) • a := by
      rw [← hExp s]
      change P i + A.ρ (g^i) (P j) = _
      exact (hP i j).symm.trans (hReduce (i+j))
    rw [sub_add_eq_add_sub,add_comm (A.ρ s (P j)) (P i),hEq,add_sub_cancel_left]

#print axioms characterBrauer_eq_carry
#print axioms carry_class_zero_iff_norm

end CasselsCyclicCarryNormKernelScratch
