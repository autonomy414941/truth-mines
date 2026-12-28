-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderCoefficientSeries4

/-! # Cofinite equality with the actual maximal local order

A single nonzero integer clears the genuinely integral global basis
in the monogenic power basis. At every finite prime outside its
support, the completed monogenic order contains the dense global
integer image and is the entire product of local integer rings. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Global

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "A" => 𝓞 E₀

private theorem finiteRatFamily_clearDenominators4 {ι : Type*} [Fintype ι]
    (r : ι → ℚ) : ∃ D : ℕ, 0 < D ∧
      ∀ i, (D : ℚ)*r i ∈ Set.range (algebraMap ℤ ℚ) := by
  let D := ∏ i, (r i).den
  refine ⟨D,Finset.prod_pos (fun i _ => (r i).den_pos),?_⟩
  intro i
  obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  let x := r i
  have he : (x.den : ℚ)*x = x.num := by rw [mul_comm,x.mul_den_eq_num]
  refine ⟨(t : ℤ)*x.num,?_⟩
  calc
    _ = (t : ℚ)*(x.num : ℚ) := by simp
    _ = (t : ℚ)*((x.den : ℚ)*x) := by rw [he]
    _ = (D : ℚ)*r i := by
      rw [show D = x.den*t from ht,Nat.cast_mul]
      change _ = (x.den : ℚ)*t*x
      ring

/-- A global denominator works for every integer of the actual
number field, not just for the chosen field generator. -/
theorem monogenicGlobalIntegerDenominator4 (hP : P.Monic) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : A,
      (D : ℚ) • (algebraMap A E₀ x) ∈ Set.range (monogenicRatEmbed4 P) := by
  let b := monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP
  let d := RingOfIntegers.basis E₀
  let I := Module.Free.ChooseBasisIndex ℤ A
  let : Fintype I := Fintype.ofFinite I
  let r (i : I) (j : Fin P.natDegree) := b.repr (algebraMap A E₀ (d i)) j
  obtain ⟨D,hD,hcoord⟩ := finiteRatFamily_clearDenominators4
    (fun u : I × Fin P.natDegree => r u.1 u.2)
  have hmem (i : I) :
      (D : ℚ) • (algebraMap A E₀ (d i)) ∈ Set.range (monogenicRatEmbed4 P) := by
    apply (monogenicBaseMap4_mem_range_iff (algebraMap ℤ ℚ) P hP _).mpr
    intro j
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact hcoord (i,j)
  choose u hu using hmem
  refine ⟨D,hD,fun x => ?_⟩
  have hx : ∑ i : I, (d.repr x i) • algebraMap A E₀ (d i) = algebraMap A E₀ x := by
    simpa only [map_sum,map_zsmul] using
      (congrArg (algebraMap A E₀) (d.sum_repr x))
  refine ⟨∑ i : I, (d.repr x i) • u i,?_⟩
  rw [map_sum]
  simp_rw [map_zsmul,hu]
  rw [←hx,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

end Global

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "A" => 𝓞 E₀
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => monogenicLocalProductIntegers4 P v

@[reducible] local instance localGoodAboveNormedAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w
@[reducible] local instance localGoodProductAlgebra4 :
    Algebra F (monogenicLocalProduct4 P v) :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

/-- The actual diagonal into the completed étale product. -/
def monogenicGlobalToLocalProduct4 : E₀ →+* monogenicLocalProduct4 P v :=
  RingHom.pi fun w => algebraMap E₀ w.val.Completion

/-- The relevant diagonal polynomial-order map agrees with its
canonical completed-order extension on the root and on all scalars. -/
theorem monogenicGlobalToLocalProduct4_comp :
    (monogenicGlobalToLocalProduct4 P v).comp (monogenicRatEmbed4 P) =
      (monogenicLocalOrderEmbed4 P v).comp
        (monogenicBaseMap4 (algebraMap ℤ O) P) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro r
    funext w
    change algebraMap E₀ w.val.Completion (monogenicRatEmbed4 P (AdjoinRoot.of P r)) =
      monogenicLocalOrderEmbed4 P v (monogenicBaseMap4 (algebraMap ℤ O) P (AdjoinRoot.of P r)) w
    simp only [monogenicBaseMap4,AdjoinRoot.map_of]
    change _ = monogenicLocalOrderEmbed4 P v
      (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) (algebraMap ℤ O r)) w
    rw [monogenicLocalOrderEmbed4_coeff]
    simp
  · funext w
    change algebraMap E₀ w.val.Completion (monogenicRatEmbed4 P (AdjoinRoot.root P)) =
      monogenicLocalOrderEmbed4 P v (monogenicBaseMap4 (algebraMap ℤ O) P (AdjoinRoot.root P)) w
    simp only [monogenicBaseMap4,AdjoinRoot.map_root]
    change _ = monogenicLocalOrderEmbed4 P v
      (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v)) w
    rw [monogenicLocalOrderEmbed4_root]

/-- The simultaneous actual global integer image is dense in the
product of the integer rings at the true places lying over v. -/
theorem monogenicLocalProductIntegers4_le_closure_diagonal :
    (Z : Set (monogenicLocalProduct4 P v)) ⊆
      closure (Set.range fun x : A => monogenicGlobalToLocalProduct4 P v (algebraMap A E₀ x)) := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let S : Set (FinPlace E₀) := {w | w.comap (algebraMap ℚ E₀) = v}
  have hS : S.Finite := FinPlace.finite_comap (algebraMap ℚ E₀) v
  let e := FinPlace.aboveEquiv (algebraMap ℚ E₀) v
  let idx (w : FinPlace E₀) (h : w ∈ S) : W := ⟨Place.fin w,FinPlace.over h⟩
  let a (w : FinPlace E₀) : w.place.Completion :=
    if h : w ∈ S then x (idx w h) else 0
  have ha (w : FinPlace E₀) (hw : w ∈ S) : ‖a w‖ ≤ 1 := by
    dsimp only [a]
    rw [dite_eq_left hw]
    have hh : x (idx w hw) ∈ integers w.place.Completion := hx (idx w hw)
    exact mem_integers.mp hh
  obtain ⟨y,hy⟩ := FinPlace.approx_integer_set hS a ha (ε := fun _ => ε) (fun _ _ => hε)
  refine ⟨monogenicGlobalToLocalProduct4 P v (algebraMap A E₀ y),⟨y,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm,pi_norm_lt_iff hε]
  intro w
  obtain ⟨u,rfl⟩ := e.surjective w
  have hu : u.val ∈ S := u.property
  change ‖algebraMap E₀ u.val.place.Completion (algebraMap A E₀ y)-x (idx u.val hu)‖ < ε
  simpa [a,hu] using hy u.val hu

/-- The monogenic order image is closed in the actual completed
product because its integral power-basis coordinates are closed. -/
theorem monogenicLocalOrderRange4_isClosed (hP : P.Monic) :
    IsClosed (Set.range (monogenicLocalOrderEmbed4 P v)) := by
  have he : Set.range (monogenicLocalOrderEmbed4 P v) =
      ⋂ j : Fin (monogenicLocalIntegralPoly4 P v).natDegree,
        {x : monogenicLocalProduct4 P v |
          ‖(monogenicLocalPowerBasis4 P v hP).repr x j‖ ≤ 1} := by
    ext x
    rw [monogenicLocalOrderRange4_iff P v hP]
    simp
  rw [he]
  exact isClosed_iInter fun j => isClosed_le
    (monogenicLocalPowerBasis4_coord_continuous P v hP j).norm continuous_const

/-- A place where the global denominator has unit norm has no local
order defect: the canonical complete integral embedding is surjective. -/
theorem monogenicLocalOrderIntoIntegers4_good_surjective (hP : P.Monic) (D : ℕ)
    (hD : ∀ x : A, (D : ℚ) • (algebraMap A E₀ x) ∈ Set.range (monogenicRatEmbed4 P))
    (hv : ‖(D : F)‖ = 1) :
    Function.Surjective (monogenicLocalOrderIntoIntegers4 P v hP) := by
  let diag := monogenicGlobalToLocalProduct4 P v
  have hD0 : (D : F) ≠ 0 := by
    intro h
    rw [h,norm_zero] at hv
    exact zero_ne_one hv
  let a : O := ⟨(D : F)⁻¹,by
    rw [mem_integers,norm_inv,hv,inv_one]⟩
  have hsub : Set.range (fun y : A => diag (algebraMap A E₀ y)) ⊆
      Set.range (monogenicLocalOrderEmbed4 P v) := by
    rintro z ⟨y,rfl⟩
    obtain ⟨u,hu⟩ := hD y
    let t : AdjoinRoot (monogenicLocalIntegralPoly4 P v) := monogenicBaseMap4 (algebraMap ℤ O) P u
    have he : monogenicLocalOrderEmbed4 P v t = (D : F) • diag (algebraMap A E₀ y) := by
      have hh := RingHom.congr_fun (monogenicGlobalToLocalProduct4_comp P v) u
      change diag (monogenicRatEmbed4 P u) = monogenicLocalOrderEmbed4 P v t at hh
      rw [←hh,hu,Nat.cast_smul_eq_nsmul,map_nsmul,Nat.cast_smul_eq_nsmul]
    refine ⟨AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) a*t,?_⟩
    rw [map_mul,he]
    funext w
    change monogenicLocalOrderEmbed4 P v (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) a) w *
      ((D : F) • diag (algebraMap A E₀ y)) w = _
    rw [monogenicLocalOrderEmbed4_coeff]
    change algebraMap F w.val.Completion ((D : F)⁻¹) *
      (algebraMap F w.val.Completion (D : F) * diag (algebraMap A E₀ y) w) = _
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hD0,map_one,one_mul]
  have hcl := closure_minimal hsub (monogenicLocalOrderRange4_isClosed P v hP)
  intro x
  have hx := monogenicLocalProductIntegers4_le_closure_diagonal P v x.property
  obtain ⟨u,hu⟩ := hcl hx
  exact ⟨u,Subtype.ext hu⟩

/-- The actual monogenic completion is the maximal integer order
outside finitely many rational primes. -/
theorem monogenicLocalOrderIntoIntegers4_cofinite_surjective (hP : P.Monic) :
    ∀ᶠ v : FinPlace ℚ in Filter.cofinite,
      Function.Surjective (monogenicLocalOrderIntoIntegers4 P v hP) := by
  obtain ⟨D,hD0,hD⟩ := monogenicGlobalIntegerDenominator4 P hP
  have hinj : Function.Injective (fun v : FinPlace ℚ => v.resPrime.val) := by
    intro v w h
    exact FinPlace.resPrime_injective (by simp) (Subtype.ext h)
  have hf : {v : FinPlace ℚ | v.resPrime.val ≤ D}.Finite :=
    (Set.finite_le_nat D).preimage hinj.injOn
  filter_upwards [hf.eventually_cofinite_notMem] with w hw
  have hp : ¬ w.resPrime.val ∣ D := fun hd => hw (Nat.le_of_dvd hD0 hd)
  have hunit : ‖(D : w.place.Completion)‖ = 1 := by
    have he : ‖(D : w.place.Completion)‖ = w.abv (D : ℚ) := by
      rw [←map_natCast (algebraMap ℚ w.place.Completion)]
      exact w.place.norm_algebraMap _
    rw [he]
    have hn : (D : 𝓞 ℚ) ∉ w.asIdeal := by
      rwa [w.natCast_mem]
    have h := (w.abv_eq_one_iff (D : 𝓞 ℚ)).mpr hn
    simpa using h
  exact monogenicLocalOrderIntoIntegers4_good_surjective P w hP D hD hunit

/-- At a maximal-order place the whole normalized family consists
only of the maximal lattice, and its colength is zero. -/
theorem normalizedLocalOrderLattice4_top_of_surjective (hP : P.Monic)
    (hs : Function.Surjective (monogenicLocalOrderIntoIntegers4 P v hP))
    (M : NormalizedLocalOrderLattice4 P v hP) : M.carrier = ⊤ := by
  let J : Ideal Z :=
    { carrier := M.carrier
      zero_mem' := M.carrier.zero_mem
      add_mem' := M.carrier.add_mem
      smul_mem' := fun r x hx => by
        obtain ⟨u,hu⟩ := hs r
        exact M.stable r ⟨u,hu⟩ x hx }
  have hJ : Ideal.span (M.carrier : Set Z) ≤ J :=
    Ideal.span_le.mpr (fun _ hx => hx)
  rw [M.saturated] at hJ
  exact congrArg (fun I : Ideal Z => I.toAddSubgroup) (top_unique hJ)

private theorem truncatedGeometricPoly_sum_one4 (a e : ℕ) :
    (∑ i : Fin (a+1), (Polynomial.X : ℂ[X])^(e*i.val) *
      (if i.val<a then 1-X^e else 1)) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.isLt,ite_eq_left,Fin.val_last,lt_irrefl,ite_false,mul_one]
  simp_rw [pow_mul]
  rw [←Finset.sum_mul,Fin.sum_univ_eq_sum_range,geom_sum_mul_neg,sub_add_cancel]

/-- At a genuine maximal-order place its conductor correction is
identically one as a polynomial, not just at a special value. -/
theorem monogenicLocalOrderEulerNumerator4_eq_one_of_surjective (hP : P.Monic)
    (hs : Function.Surjective (monogenicLocalOrderIntoIntegers4 P v hP)) :
    localOrderEulerNumerator4 P v hP = 1 := by
  let M0 : NormalizedLocalOrderLattice4 P v hP :=
    { carrier := ⊤
      stable := fun _ _ _ _ => AddSubgroup.mem_top _
      saturated := by simp }
  have huniq (M : NormalizedLocalOrderLattice4 P v hP) : M = M0 :=
    NormalizedLocalOrderLattice4.ext
      (normalizedLocalOrderLattice4_top_of_surjective P v hP hs M)
  have hδ : monogenicLocalOrderColength4 P v hP = 0 := by
    have he := monogenicLocalOrderColength4_spec P v hP
    have htop := RingHom.range_eq_top_of_surjective _ hs
    rw [htop] at he
    change (⊤ : AddSubgroup Z).index = _ at he
    rw [AddSubgroup.index_top] at he
    exact (Nat.pow_right_injective (rationalLocalAbsNorm_prime4 v).one_lt)
      (he.symm.trans (pow_zero _).symm)
  have hℓ (M : NormalizedLocalOrderLattice4 P v hP) :
      normalizedLocalOrderColength4 P v hP M = 0 := by
    have he := normalizedLocalOrderColength4_spec P v hP M
    rw [normalizedLocalOrderLattice4_top_of_surjective P v hP hs M,AddSubgroup.index_top] at he
    exact (Nat.pow_right_injective (rationalLocalAbsNorm_prime4 v).one_lt)
      (he.symm.trans (pow_zero _).symm)
  have hvalid (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ) :
      localValuationValid4 P v hP M k := fun x _ => hs _
  unfold localOrderEulerNumerator4
  rw [Finset.sum_eq_single M0]
  · simp only [hvalid,ite_true,localTruncatedTupleWeight4,hℓ,zero_add,hδ,Nat.sub_zero]
    simp_rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
    let g (w : W) (a : Fin (localOrderTailCutoff4 P v hP w+1)) : ℂ[X] :=
      X^(localProductInertiaDegree4 P v w*a.val)*localTruncatedTailFactor4 P v hP w a
    change (∑ t : LocalTruncatedTuple4 P v hP, ∏ w : W, g w (t w)) = 1
    rw [(Fintype.prod_sum g).symm]
    apply Finset.prod_eq_one
    intro w _
    exact truncatedGeometricPoly_sum_one4 _ _
  · intro M _ hM
    exact False.elim (hM (huniq M))
  · intro h
    exact False.elim (h (by simp))

/-- The true conductor correction equals one at cofinitely many primes. -/
theorem monogenicLocalOrderEulerNumerator4_cofinite_eq_one (hP : P.Monic) :
    ∀ᶠ v : FinPlace ℚ in Filter.cofinite, localOrderEulerNumerator4 P v hP = 1 :=
  (monogenicLocalOrderIntoIntegers4_cofinite_surjective P hP).mono
    (fun v hv => monogenicLocalOrderEulerNumerator4_eq_one_of_surjective P v hP hv)

end Local

end TruthMines.Results.GL4BeyondEndoscopy
