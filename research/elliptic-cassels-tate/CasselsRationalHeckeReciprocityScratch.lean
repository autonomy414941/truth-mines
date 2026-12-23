import CasselsArchMatchedCharacterValueScratch
import CasselsFiniteTateCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRationalHeckeReciprocityScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Place.Infinity TruthMines.Core.NumberTheory.Transcendence
open CasselsRationalCircleTorsionScratch CasselsRationalRootNormalizationScratch
open CasselsFiniteTateCharacterScratch CasselsArchMatchedCharacterValueScratch
open CasselsArchRelativeBrauerInvariantScratch
open scoped Classical

section Hecke

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

/-- The analytic character in the same positively oriented rational
coordinate as the Brauer invariant. -/
def rationalHecke : Idele K →* Multiplicative rationalModIntegers :=
  letI : NeZero (orderOf ψ) := ⟨ψ.orderOf_pos.ne'⟩
  rationalCharacter (orderOf ψ) ψ.toChar.toUnits (fun x => ψ.apply_pow_orderOf x)

def rationalComponent (v : Place K) : v.Completionˣ →* Multiplicative rationalModIntegers :=
  (rationalHecke ψ).comp (Idele.single v)

@[simp] theorem rationalComponent_root (v : Place K) (a : v.Completionˣ) :
    (rationalRoot ((rationalComponent ψ v a).toAdd)).toMul.val = ψ.component v a := by
  letI : NeZero (orderOf ψ) := ⟨ψ.orderOf_pos.ne'⟩
  exact congrArg Units.val
    (rationalCharacter_root (orderOf ψ) ψ.toChar.toUnits (fun x => ψ.apply_pow_orderOf x) (Idele.single v a))

/-- The analytic normalized local values at a principal idèle have
finite support. -/
theorem rationalComponent_finite_support (a : Kˣ) :
    Set.Finite (Function.support (fun v : Place K =>
      (rationalComponent ψ v (Idele.diag a v)).toAdd)) := by
  refine (ψ.component_finsupp (Idele.diag a)).subset ?_
  intro v hv
  intro he
  apply hv
  apply rationalRoot_injective
  apply Additive.toMul.injective
  apply Units.ext
  rw [rationalComponent_root,map_zero]
  exact he

/-- Analytic principal reciprocity in additive normalized rational
coordinates, before comparing ramified finite Brauer invariants. -/
theorem rationalComponent_principal_sum (a : Kˣ) :
    (∑ᶠ v : Place K, (rationalComponent ψ v (Idele.diag a v)).toAdd) = 0 := by
  let g (v : Place K) := (rationalComponent ψ v (Idele.diag a v)).toAdd
  let c (v : Place K) := ψ.component v (Idele.diag a v)
  have hC : Function.HasFiniteMulSupport c := ψ.component_finsupp (Idele.diag a)
  let T := hC.toFinset
  let j : rationalModIntegers →+ Additive qbar :=
    { toFun := fun r => Additive.ofMul (rationalRoot r).toMul.val
      map_zero' := by
        change Additive.ofMul (rationalRoot 0).toMul.val = 0
        rw [map_zero]
        rfl
      map_add' := fun a b => by
        change Additive.ofMul (rationalRoot (a+b)).toMul.val =
          Additive.ofMul ((rationalRoot a).toMul.val * (rationalRoot b).toMul.val)
        rw [map_add]
        rfl }
  have hj : Function.Injective j := by
    intro x y h
    apply rationalRoot_injective
    apply Additive.toMul.injective
    apply Units.ext
    exact h
  have hg (v : Place K) : j (g v) = Additive.ofMul (c v) :=
    congrArg Additive.ofMul (rationalComponent_root ψ v _)
  have hs : Function.support g ⊆ T := by
    intro v hv
    apply hC.mem_toFinset.2
    intro hc
    apply hv
    apply hj
    rw [hg,hc,map_zero]
    rfl
  have hp : (∏ v ∈ T, c v) = 1 :=
    (finprod_eq_prod c hC).symm.trans
      ((ψ.finprod_component (Idele.diag a)).trans (ψ.principal a))
  change (∑ᶠ v, g v) = 0
  apply hj
  rw [finsum_eq_sum_of_support_subset g hs,map_sum,map_zero]
  simp only [hg]
  exact (ofMul_prod T c).symm.trans (congrArg Additive.ofMul hp)

end Hecke

private theorem rationalRoot_half :
    (rationalRoot (rationalClass ((1 : ℚ)/2))).toMul.val = -1 := by
  let q : rationalModIntegers := finiteInvariantIntoRationalModIntegers 2 (1 : ZMod 2)
  have he : q = rationalClass ((1 : ℚ)/2) := by
    exact finiteInvariantIntoRationalModIntegers_intCast 2 1
  rw [← he]
  have hq : q ≠ 0 := by
    intro hh
    have h := finiteInvariantIntoRationalModIntegers_injective 2
      (hh.trans (map_zero (finiteInvariantIntoRationalModIntegers 2)).symm)
    exact one_ne_zero h
  have hs : q + q = 0 := by
    change finiteInvariantIntoRationalModIntegers 2 (1 : ZMod 2) +
      finiteInvariantIntoRationalModIntegers 2 (1 : ZMod 2) = 0
    rw [← map_add,show (1 : ZMod 2) + 1 = 0 by decide,map_zero]
  let r := (rationalRoot q).toMul.val
  have h2 : r*r = 1 := by
    have hh := congrArg rationalRoot hs
    rw [map_add,map_zero] at hh
    exact congrArg (fun x : Additive qbarˣ => x.toMul.val) hh
  have hne : r ≠ 1 := by
    intro hn
    apply hq
    apply rationalRoot_injective
    apply Additive.toMul.injective
    apply Units.ext
    rw [map_zero]
    exact hn
  have hh : (r-1)*(r+1) = 0 := calc
    _ = r*r-1 := by ring
    _ = 0 := by rw [h2,sub_self]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hh).resolve_left (sub_ne_zero.mpr hne))

section Arch

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace χ.H}

/-- The archimedean analytic factor is exactly the same half-integer
value as the normalized real Brauer scalar evaluation. -/
theorem rationalComponent_arch (h : (Place.inf w).comap (algebraMap K χ.H) = Place.inf v)
    (a : (Place.inf v).Completionˣ) :
    (rationalComponent χ.hecke (Place.inf v) a).toAdd = (archValueOnScalar v w a).toAdd := by
  apply rationalRoot_injective
  apply Additive.toMul.injective
  apply Units.ext
  rw [rationalComponent_root,matched_arch_component χ h,archValueOnScalar]
  by_cases hw : w.IsComplex
  · by_cases hs : sign v a = 1
    · simp [hw,hs,signToHalf]
    · rw [if_pos ⟨hw,hs⟩,if_pos hw]
      simp only [MonoidHom.comp_apply,signToHalf,MonoidHom.coe_mk,OneHom.coe_mk,if_neg hs]
      change (-1 : qbar) = (rationalRoot (rationalClass ((1 : ℚ)/2))).toMul.val
      exact rationalRoot_half.symm
  · simp [hw]

end Arch

#print axioms rationalComponent_principal_sum
#print axioms rationalComponent_arch

end CasselsRationalHeckeReciprocityScratch
