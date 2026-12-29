/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalPartialPoleDichotomy
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.CentralCharacterRatio

/-! The global abelian fibre comparison through actual partial Euler
products, not uniqueness of the roots of a local power. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Filter Topology Set
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open scoped Classical IsMulCommutative
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
variable (e : F≤L) [letI := incAlg e; IsGalois F L]
  [letI := incAlg e; IsMulCommutative Gal(L/F)]
variable {n : ℕ}
local notation "C" => heckeBaseChangeKer e

/-- Global family of unramified twists, totalized by the original parameter at ramified
places. The fallback is not a ramified local twist formula: all Euler comparisons exclude
those places. -/
def totalHeckeTwist (a : FinPlace F→SatakeParameter n) (η : CFT.Hecke F) (v : FinPlace F) :
    SatakeParameter n :=
  if h : η.Unramified v then (a v).twistHecke η v h else a v

/-- The converse direction of the fibre description: a single actual
norm-kernel character twist disappears after residue-degree base change. -/
theorem baseChange_twist_normKernel (η : C)
    (v : FinPlace F) (w : FinPlace L) (hw : w.comap (inc e)=v)
    (hη : η.val.Unramified v) (a : SatakeParameter n) :
    (a.twistHecke η.val v hη).baseChange (inc e) w=a.baseChange (inc e) w := by
  let u : ℂˣ := Units.mk0 (η.val.euler v:ℂ) (by exact_mod_cast η.val.euler_ne_zero.mpr hη)
  have he : η.val.euler v ^ w.relF (inc e)=1 := by
    rw [←hη.euler_baseChange hw,(mem_heckeBaseChangeKer e).mp η.property,CFT.Hecke.euler_one]
  have hu : u^w.relF (inc e)=1 := by
    apply Units.ext
    change (η.val.euler v:ℂ)^w.relF (inc e)=1
    exact_mod_cast he
  apply Subtype.ext
  change ((a.eigenvalues.map fun z=>u*z).map fun z=>z^w.relF (inc e))=
    a.eigenvalues.map fun z=>z^w.relF (inc e)
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun z _=>by
    change (u*z)^w.relF (inc e)=z^w.relF (inc e)
    rw [mul_pow,hu,one_mul]

/-- Local projection formula on the norm-kernel character family. If two
base-change parameters match above a place, both finite products of cross
and self denominators agree there. -/
theorem localEuler_twists_eq_of_baseChange (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ w∈Artin.above e v,w.relF (inc e)=Module.finrank F L)
    (a b : FinPlace F→SatakeParameter n)
    (h : ∀ w∈Artin.above e v,(a v).baseChange (inc e) w=(b v).baseChange (inc e) w)
    (s : ℂ) :
    (∏ η : C,((totalHeckeTwist a η.val v).tensor (b v).conj).eulerDen v s)=
      ∏ η : C,((totalHeckeTwist a η.val v).tensor (a v).conj).eulerDen v s := by
  letI := incAlg e
  have e₁ := SatakeParameter.rankinSelberg_eulerDen_baseChange_prod_above_eq_prod_twists
    e v hdeg (a v) (b v) s
  have e₂ := SatakeParameter.rankinSelberg_eulerDen_baseChange_prod_above_eq_prod_twists
    e v hdeg (a v) (a v) s
  simp only [totalHeckeTwist,dif_pos (unramified_of_mem_heckeBaseChangeKer e v hdeg _)]
  rw [←e₁,←e₂]
  exact Finset.prod_congr rfl fun w hw=>by rw [←h w hw]

/-- The global finite product of partial Euler products on the actual
common absolute convergence half-plane. No interchange of a divergent
product or comparison of missing local factors occurs. -/
theorem partialEuler_twists_eq_of_matchingBaseChange
    (S : Finset (FinPlace F)) (a b : FinPlace F→SatakeParameter n)
    (hdeg : ∀ v∉S,letI := incAlg e; ∑ w∈Artin.above e v,w.relF (inc e)=Module.finrank F L)
    (h : ∀ v∉S,∀ w∈Artin.above e v,(a v).baseChange (inc e) w=(b v).baseChange (inc e) w)
    (s : ℂ)
    (ha : ∀ η : C,HasProd (fun v : {v : FinPlace F // v∉S}=>
      (((totalHeckeTwist a η.val v.val).tensor (a v.val).conj).eulerDen v.val s)⁻¹)
      (partialRankinSelbergL S (totalHeckeTwist a η.val) (fun v=>(a v).conj) s))
    (hb : ∀ η : C,HasProd (fun v : {v : FinPlace F // v∉S}=>
      (((totalHeckeTwist a η.val v.val).tensor (b v.val).conj).eulerDen v.val s)⁻¹)
      (partialRankinSelbergL S (totalHeckeTwist a η.val) (fun v=>(b v).conj) s)) :
    (∏ η : C,partialRankinSelbergL S (totalHeckeTwist a η.val) (fun v=>(b v).conj) s)=
      ∏ η : C,partialRankinSelbergL S (totalHeckeTwist a η.val) (fun v=>(a v).conj) s := by
  rw [←(hasProd_prod (s:=Finset.univ) (fun η _=>hb η)).tprod_eq,
    ←(hasProd_prod (s:=Finset.univ) (fun η _=>ha η)).tprod_eq]
  apply tprod_congr
  intro v
  simp only [Finset.prod_inv_distrib]
  exact congrArg Inv.inv (localEuler_twists_eq_of_baseChange e v.val (hdeg v.val v.property) a b
    (h v.val v.property) s)

/-- Classical pole-counting recognition step. Here the meromorphic functions
are the actual continuations of the preceding Euler products; their
orders are obtained by the Rankin–Selberg pole/nonvanishing theorem. -/
theorem order_counting_fibre {I : Type*} [Fintype I] (i₀ : I)
    (P Q : I→ℂ→ℂ) (hP : ∀ i,Meromorphic (P i)) (hQ : ∀ i,Meromorphic (Q i))
    (hpeq : meromorphicOrderAt (P i₀) 1=(-1:ℤ))
    (hPord : ∀ i,meromorphicOrderAt (P i) 1≤0)
    (c : ℝ) (he : ∀ s,c<s.re→(∏ i,P i s)=∏ i,Q i s) :
    ∃ i,meromorphicOrderAt (Q i) 1≠0 := by
  by_contra! h
  have hProdP : Meromorphic (∏ i,P i) := Meromorphic.prod (fun i _=>hP i)
  have hProdQ : Meromorphic (∏ i,Q i) := Meromorphic.prod (fun i _=>hQ i)
  have he' := meromorphicOrderAt_eq_of_eqOn_rightHalfPlane hProdP hProdQ
    (fun s hs=>by simpa only [Finset.prod_apply] using he s hs) 1
  rw [meromorphicOrderAt_prod (fun i _=>hP i 1),meromorphicOrderAt_prod (fun i _=>hQ i 1)] at he'
  rw [Finset.sum_eq_zero fun i _=>h i] at he'
  have hlt : (∑ i,meromorphicOrderAt (P i) 1)<0 := by
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i₀),hpeq]
    exact add_neg_of_neg_of_nonpos (WithTop.coe_lt_coe.mpr (by omega : (-1:ℤ)<0))
      (Finset.sum_nonpos fun i _=>hPord i)
  exact hlt.ne he'

end TruthMines.Core.NumberTheory.Automorphic.Global

