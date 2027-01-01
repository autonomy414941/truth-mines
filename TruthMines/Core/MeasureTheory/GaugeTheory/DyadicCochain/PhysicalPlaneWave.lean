/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.FlatWords
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.GenuineBlockedCellHessian
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Actual plane-wave values at integer fine-link coordinates

The coarse periodic character and the sixteen fine aliases are
related by the literal Euclidean integer division by two. The pure
wave path sum is evaluated from the signed ordered occurrences, giving
the previously checked original Laurent symbol.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell DyadicCochain

variable (K : Fin 4→ℕ) [∀ i,NeZero (K i)]

abbrev CellChar := AddChar (Site4D K) ℂ

def coarseAxis (i : Axis) : Site4D K := fun j=>if j=i then 1 else 0

theorem exists_halfPhase (ψ : CellChar K) :
    ∃ z : FourierLink,(∀ i,‖z i‖=1) ∧ (∀ i,0≤(z i).re) ∧
      (∀ i,z i^2=ψ (coarseAxis K i)) := by
  have h (i : Axis) : ∃ a : ℂ,‖a‖=1 ∧ 0≤a.re ∧ a^2=ψ (coarseAxis K i) := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (ψ (coarseAxis K i)) (by decide : 0<2)
    have hn := congrArg norm ha
    rw [norm_pow,ψ.norm_apply] at hn
    have ha1 : ‖a‖=1 := by nlinarith [norm_nonneg a]
    by_cases hr : 0≤a.re
    · exact ⟨a,ha1,hr,ha⟩
    · exact ⟨-a,by simpa using ha1,by simp; linarith,by simpa using ha⟩
  choose z hn hr hs using h
  exact ⟨z,hn,hr,hs⟩

def integerMonomial (z : FourierLink) (x : FinePoint) : ℂ := ∏ i,z i^(x i)

theorem integerMonomial_move (z : FourierLink) (hz : ∀ i,‖z i‖=1)
    (x : FinePoint) (a : Axis) (d : ℤ) :
    integerMonomial z (moveFine x a d)=integerMonomial z x*z a^d := by
  unfold integerMonomial
  have hn (i : Axis) : z i≠0 := by intro h; simpa [h] using hz i
  simp only [moveFine,zpow_add₀ (hn _),Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem integerMonomial_shift (z : FourierLink) (m : ShiftVector) :
    integerMonomial z (shiftPoint m)=shiftMonomial z m := by
  unfold integerMonomial shiftMonomial
  apply Finset.prod_congr rfl
  intro i _
  have h (d : Fin 3) : z i^(stepSign d)=digitMonomial (z i) d := by
    fin_cases d <;> norm_num [stepSign,digitMonomial]
  exact h (m i)

omit [∀ (i : Fin 4), NeZero (K i)] in
private theorem coarseOffset_sum (x : FinePoint) :
    coarseOffset K x=∑ i : Axis,(x i/2) • coarseAxis K i := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [coarseAxis,coarseOffset,zsmul_eq_mul]
  · intro i _ hi
    simp [coarseAxis,Ne.symm hi]
  · simp

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem char_coarseOffset (ψ : CellChar K) (x : FinePoint) :
    ψ (coarseOffset K x)=∏ i,(ψ (coarseAxis K i))^(x i/2) := by
  rw [coarseOffset_sum]
  have h := map_sum ψ.toAddMonoidHom (fun i : Axis=>(x i/2) • coarseAxis K i) Finset.univ
  have he := congrArg Additive.toMul h
  change ψ (∑ i : Axis,(x i/2) • coarseAxis K i)=
    ∏ i : Axis,ψ ((x i/2) • coarseAxis K i) at he
  rw [he]
  simp_rw [AddChar.map_zsmul_eq_zpow]

theorem vertexPoint_fineParity_mod (x : FinePoint) (i : Axis) :
    vertexPoint (fineParity x) i=x i%2 := by
  have h := congrArg Fin.val (congrFun (binaryCode_fineParity x) i)
  by_cases hi : vertexBit (fineParity x) i
  · simp [binaryCode,vertexPoint,parity,hi] at h ⊢
    omega
  · simp [binaryCode,vertexPoint,parity,hi] at h ⊢
    omega

theorem phaseProduct_fineParity (z : FourierLink) (x : FinePoint) :
    phaseProduct z (fineParity x)=∏ i,z i^(x i%2) := by
  unfold phaseProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [← vertexPoint_fineParity_mod x i]
  cases h : vertexBit (fineParity x) i <;> simp [vertexPoint,h]

omit [∀ (i : Fin 4), NeZero (K i)] in
/-- The actual translated site and the native alias phase agree exactly,
also for negative fine offsets and arbitrary periodic coarse sizes. -/
theorem aliasMonomial (ψ : CellChar K) (z : FourierLink)
    (hz : ∀ i,‖z i‖=1) (hs : ∀ i,z i^2=ψ (coarseAxis K i))
    (l : Vertex) (x : FinePoint) :
    ψ (coarseOffset K x)*phaseProduct (aliasPhase z l) (fineParity x)=
      integerMonomial (aliasPhase z l) x := by
  rw [char_coarseOffset,phaseProduct_fineParity,← Finset.prod_mul_distrib,integerMonomial]
  apply Finset.prod_congr rfl
  intro i _
  let a := aliasPhase z l i
  have ha : a≠0 := by
    intro h
    have hn := aliasPhase_unit hz l i
    change ‖a‖=1 at hn
    simp [h] at hn
  have hsq : ψ (coarseAxis K i)=a^2 := by rw [← hs i]; exact (aliasPhase_square z l i).symm
  rw [hsq]
  change (a^2)^(x i/2)*a^(x i%2)=a^(x i)
  rw [← zpow_natCast a 2,← zpow_mul,← zpow_add₀ ha]
  congr 1
  omega

def modeField (ψ : CellChar K) (v : FourierCell) : FineLink K→ℂ :=
  fun e=>ψ e.1*v e.2.1 e.2.2

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem modeField_physicalEdge (ψ : CellChar K) (z : FourierLink)
    (hz : ∀ i,‖z i‖=1) (hs : ∀ i,z i^2=ψ (coarseAxis K i))
    (u : FourierCell) (c : Site4D K) (p : Occurrence) :
    modeField K ψ (aliasInverse z u) (physicalEdge K c p)=
      ψ c*(1/4:ℂ)*(∑ l : Vertex,integerMonomial (aliasPhase z l) p.1*u l p.2.1) := by
  unfold modeField physicalEdge aliasInverse
  rw [AddChar.map_add_eq_mul,scalarAliasInverse_eq]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he := aliasMonomial K ψ z hz hs l p.1
  linear_combination (ψ c*(1/4:ℂ)*u l p.2.1)*he

def waveValue (z v : FourierLink) (p : Occurrence) : ℂ :=
  integerMonomial z p.1*v p.2.1

def waveSignedWord (z v : FourierLink) (l : List Occurrence) : ℂ :=
  (l.map fun p=>if p.2.2 then waveValue z v p else -waveValue z v p).sum

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem mode_signedWord (ψ : CellChar K) (z : FourierLink)
    (hz : ∀ i,‖z i‖=1) (hs : ∀ i,z i^2=ψ (coarseAxis K i))
    (u : FourierCell) (c : Site4D K) (w : List Occurrence) :
    signedWord K (modeField K ψ (aliasInverse z u)) c w =
      ψ c*(1/4:ℂ)*(∑ l : Vertex,waveSignedWord (aliasPhase z l) (u l) w) := by
  induction w with
  | nil=>simp [signedWord,waveSignedWord]
  | cons p w ih=>
    change signedOccurrence K (modeField K ψ (aliasInverse z u)) c p+
      signedWord K (modeField K ψ (aliasInverse z u)) c w=_
    rw [ih]
    simp only [signedOccurrence,modeField_physicalEdge K ψ z hz hs u c p,
      waveSignedWord,List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
    congr 1
    cases h : p.2.2 <;> simp [waveValue,Finset.mul_sum]

theorem wave_plaquette (z v : FourierLink) (hz : ∀ i,‖z i‖=1)
    (x : Vertex) (r : Plane) :
    waveSignedWord z v (plaquetteWord x r)=phaseProduct z x*
      (fineGradient z r.val.1*v r.val.2-fineGradient z r.val.2*v r.val.1) := by
  have hp : integerMonomial z (vertexPoint x)=phaseProduct z x := by
    unfold integerMonomial phaseProduct
    apply Finset.prod_congr rfl
    intro i _
    cases h : vertexBit x i <;> simp [vertexPoint,h]
  simp only [waveSignedWord,plaquetteWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    ite_true,ite_false,Bool.false_eq_true,waveValue,integerMonomial_move z hz,hp,zpow_one,
    fineGradient]
  ring

theorem wave_blockingWord (z v : FourierLink) (hz : ∀ i,‖z i‖=1)
    (m : ShiftVector) (o : AxisOrder) (μ : Axis) :
    waveSignedWord z v (blockingWord m o μ)=
      shiftMonomial z m*(1+z μ)*v μ+
      (1-z μ^2)*(∑ j,(stepSign (m j):ℂ)*shiftMonomial z (pathPrefix m o j)*v j) := by
  unfold waveSignedWord
  rw [blockingWord_sum]
  have he (j : Axis) :
      (if m j≠1 then
        (if (forwardOccurrence m o j).2.2 then waveValue z v (forwardOccurrence m o j)
          else -waveValue z v (forwardOccurrence m o j))+
        (if (returnOccurrence m o μ j).2.2 then waveValue z v (returnOccurrence m o μ j)
          else -waveValue z v (returnOccurrence m o μ j)) else 0)=
      (1-z μ^2)*((stepSign (m j):ℂ)*shiftMonomial z (pathPrefix m o j)*v j) := by
    have hd (d : Fin 3) : d=0 ∨ d=1 ∨ d=2 := by fin_cases d <;> simp
    have h := hd (m j)
    rcases h with h|h|h <;>
      simp [h,forwardOccurrence,returnOccurrence,waveValue,stepSign,
        integerMonomial_move z hz,integerMonomial_shift] <;> ring
  simp_rw [he,← Finset.mul_sum]
  simp only [ite_true,waveValue,integerMonomial_move z hz,integerMonomial_shift,zpow_one]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
