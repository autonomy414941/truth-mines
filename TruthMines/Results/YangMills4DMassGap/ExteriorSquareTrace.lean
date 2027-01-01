module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.Compound
import Mathlib.Tactic

/-! # Exact exterior-square trace at the original period

The compound matrix is the existing native exterior representation.
No positivity, commutation or diagonalization assumptions are needed for
this finite-dimensional trace identity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Set
open Set (powersetCard)
open TruthMines.Core.NumberTheory.Transcendence
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap.ExteriorSquare

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

omit [Fintype I] in
private theorem enum_pair (s : powersetCard I 2) :
    s.val = {enumSub s 0,enumSub s 1} := by
  ext z
  constructor
  · intro hz
    have hz' : z ∈ Set.range (enumSub s) := by
      rw [range_enumSub]; exact hz
    obtain ⟨i,rfl⟩ := hz'
    fin_cases i <;> simp
  · intro hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> exact enumSub_mem s _

private def pairOf (s : powersetCard I 2 × Bool) : {p : I×I // p.1≠p.2} :=
  if s.2 then
    ⟨(enumSub s.1 1,enumSub s.1 0),fun h=>by
      have := (enumSub s.1).injective h
      exact (by decide : (1:Fin 2)≠0) this⟩
  else
    ⟨(enumSub s.1 0,enumSub s.1 1),fun h=>by
      have := (enumSub s.1).injective h
      exact (by decide : (0:Fin 2)≠1) this⟩

omit [Fintype I] in
private theorem pairOf_unordered (s : powersetCard I 2 × Bool) :
    ({(pairOf s).val.1,(pairOf s).val.2}:Finset I)=s.1.val := by
  rcases s with ⟨s,b⟩
  cases b <;> simp [pairOf,enum_pair s,Finset.pair_comm]

omit [Fintype I] in
private theorem pairOf_bijective : Function.Bijective (pairOf (I:=I)) := by
  constructor
  · intro a b hab
    have hs : a.1=b.1 := by
      apply Subtype.ext
      rw [← pairOf_unordered a,← pairOf_unordered b,hab]
    rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    change a=b at hs
    subst b
    cases x <;> cases y <;> simp [pairOf] at hab ⊢
  · intro p
    let s : powersetCard I 2 := ⟨{p.val.1,p.val.2},by simp [p.prop]⟩
    have hpair := enum_pair s
    have h0 : enumSub s 0=p.val.1 ∨ enumSub s 0=p.val.2 := by
      have hm := enumSub_mem s 0
      change enumSub s 0 ∈ ({p.val.1,p.val.2}:Finset I) at hm
      simpa using hm
    have h1 : enumSub s 1=p.val.1 ∨ enumSub s 1=p.val.2 := by
      have hm := enumSub_mem s 1
      change enumSub s 1 ∈ ({p.val.1,p.val.2}:Finset I) at hm
      simpa using hm
    have hne : enumSub s 0≠enumSub s 1 := fun hh =>
      (by decide : (0:Fin 2)≠1) ((enumSub s).injective hh)
    rcases h0 with h0|h0 <;> rcases h1 with h1|h1
    · exact False.elim (hne (h0.trans h1.symm))
    · refine ⟨(s,false),Subtype.ext ?_⟩; simp [pairOf,h0,h1]
    · refine ⟨(s,true),Subtype.ext ?_⟩; simp [pairOf,h0,h1]
    · exact False.elim (hne (h0.trans h1.symm))

private def pairMinor (A : Matrix I I R) (p : I×I) : R :=
  A p.1 p.1*A p.2 p.2 - A p.1 p.2*A p.2 p.1

omit [Fintype I] [DecidableEq I] in
private theorem pairMinor_compound (A : Matrix I I R) (p : powersetCard I 2×Bool) :
    pairMinor A (pairOf p).val = A.compound 2 p.1 p.1 := by
  rw [Matrix.compound_apply,Matrix.det_fin_two]
  rcases p with ⟨s,b⟩
  cases b <;> simp [pairOf,pairMinor,Matrix.submatrix_apply,mul_comm]

/-- Twice the trace on the genuine second compound equals the ordinary
trace square minus the trace of the ordinary square. -/
theorem two_trace_compound (A : Matrix I I R) :
    2*(A.compound 2).trace = A.trace^2-(A^2).trace := by
  classical
  have hsum : A.trace^2-(A^2).trace = ∑ p:I×I, pairMinor A p := by
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type,pairMinor,Finset.sum_sub_distrib,Finset.sum_mul_sum]
  have hz : ∀ p : I×I, ¬p.1≠p.2 → pairMinor A p=0 := by
    rintro ⟨i,j⟩ h
    have : i=j := by simpa using h
    subst j; simp [pairMinor]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p:I×I=>p.1≠p.2)]
  have hzero : ∑ p ∈ Finset.univ.filter (fun p:I×I=>¬p.1≠p.2), pairMinor A p=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    exact hz p (Finset.mem_filter.mp hp).2
  rw [hzero,add_zero]
  rw [Finset.sum_subtype (p:=fun p:I×I=>p.1≠p.2) (Finset.univ.filter (fun p:I×I=>p.1≠p.2)) (fun p=>by simp)]
  let e : powersetCard I 2×Bool ≃ {p:I×I // p.1≠p.2} :=
    Equiv.ofBijective pairOf pairOf_bijective
  rw [← e.sum_comp (fun p=>pairMinor A p.val)]
  simp only [e,Equiv.ofBijective_apply,pairMinor_compound,Fintype.sum_prod_type]
  simp [Matrix.trace,Matrix.diag_apply,two_mul,Finset.sum_add_distrib]

theorem compound_pow (A : Matrix I I R) (L : ℕ) :
    (A^L).compound 2 = (A.compound 2)^L := by
  induction L with
  | zero => simp [Matrix.compound_one]
  | succ L ih => rw [pow_succ,Matrix.compound_mul,ih,pow_succ]

/-- Same period L on the exterior square, including singular matrices. -/
theorem same_period_exterior_square_trace (A : Matrix I I R) (L : ℕ) :
    (A^L).trace^2-(A^(2*L)).trace = 2*((A.compound 2)^L).trace := by
  rw [show 2*L=L*2 by omega,pow_mul,← two_trace_compound (A^L),compound_pow]

end TruthMines.Results.YangMills4DMassGap.ExteriorSquare
