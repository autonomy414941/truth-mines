module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.IrreducibleCharacters
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.WeylDimension
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.AlternantSpan

/-! # Weyl character and dimension formulas for the actual group SU(N)

For every positive integer N, all irreducible finite-dimensional continuous
unitary representations of the native matrix group are classified by
normalized dominant Weyl exponents. The ordinary characters are the
Schur alternant quotients, extended continuously across collisions, and
the dimensions are exactly the classical Vandermonde ratios.

Reference: D. Bump, *Lie Groups*, 2nd ed., Springer GTM 225 (2013),
Ch. 22 ("The Weyl Character Formula"), pp. 177–190, and Ch. 33
("Characters of GL(n,C)"), pp. 349–353, determinant-one
specialization (reverse exponent order, common exponent shift).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Topology
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open SUNWeylIntegration CompactGraph CompactHarmonic
variable {N : ℕ}

/-- The positive integral Schur character is the character of a
genuine irreducible representation, not the negative of one. -/
theorem exists_irrep_of_index (hN : 0<N) (k : AlternantIndex N) :
    ∃ a : IrrepClass (SUN N), schurCharacter k.exp = irrepCharacter a := by
  have hn : characterPair (schurCharacter k.exp) (schurCharacter k.exp) = 1 := by
    rw [schurCharacter_pair hN,ite_eq_left rfl]
  obtain ⟨a,h|h⟩ := norm_one_virtual_signed_irrep (schurCharacter_mem_virtual k.exp) hn
  · exact ⟨a,h⟩
  · have hp := schurCharacter_dimension_pos hN k
    rw [h,ContinuousMap.neg_apply,irrepCharacter_one,Complex.neg_re,Complex.natCast_re] at hp
    exfalso
    linarith [show (0:ℝ) ≤ a.dimension by positivity]

/-- The actual compact-group irreducible class with the given normalized
Weyl exponents. -/
def irrepOfIndex (hN : 0<N) (k : AlternantIndex N) : IrrepClass (SUN N) :=
  Classical.choose (exists_irrep_of_index hN k)

theorem irrepOfIndex_character (hN : 0<N) (k : AlternantIndex N) :
    irrepCharacter (irrepOfIndex hN k) = schurCharacter k.exp :=
  (Classical.choose_spec (exists_irrep_of_index hN k)).symm

theorem irrepOfIndex_inj (hN : 0<N) : Function.Injective (irrepOfIndex hN) := by
  intro k l he
  by_contra hne
  have hz := schurCharacter_pair hN k l
  rw [ite_eq_right hne,← irrepOfIndex_character hN,← irrepOfIndex_character hN,he,
    irrepCharacter_pair,ite_eq_left rfl] at hz
  exact one_ne_zero hz

theorem irrepOfIndex_surj (hN : 0<N) : Function.Surjective (irrepOfIndex hN) := by
  intro a
  by_contra! hne
  let f := irrepCharacter a
  let E : Set C(SUN N,ℂ) := {g | characterPair f g = 0}
  have hc : Continuous (characterPair f) :=
    (groupMean N).continuous.comp (continuous_const.mul continuous_star)
  have hclosed : IsClosed E := isClosed_eq hc continuous_const
  have hsub : (schurSpan N : Set C(SUN N,ℂ)) ⊆ E := by
    intro g hg
    change characterPair f g = 0
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k,rfl⟩ := hg
      change characterPair (irrepCharacter a) (schurCharacter k.exp) = 0
      rw [← irrepOfIndex_character hN,irrepCharacter_pair,ite_eq_right (Ne.symm (hne k))]
    | zero => simp [characterPair]
    | add g h _ _ hg hh => rw [characterPair_add_right,hg,hh,add_zero]
    | smul c g _ hg => rw [characterPair_smul_right,hg,mul_zero]
  have ht : {g : C(SUN N,ℂ) | ∃ d, g ∈ traceSpan N d} ⊆ E := by
    rintro g ⟨d,hd⟩
    exact hsub (traceSpan_le_schurSpan hN d hd)
  have hz : characterPair f f = 0 :=
    closure_minimal ht hclosed (class_mem_closure_traceSpan hN f (irrepCharacter_central a))
  change characterPair (irrepCharacter a) (irrepCharacter a) = 0 at hz
  rw [irrepCharacter_pair,ite_eq_left rfl] at hz
  exact one_ne_zero hz

/-- **Weyl classification for SU(N)**: normalized dominant exponents
classify all actual finite-dimensional continuous unitary irreducibles. -/
def weylIrrepEquiv (hN : 0<N) : AlternantIndex N ≃ IrrepClass (SUN N) :=
  Equiv.ofBijective (irrepOfIndex hN) ⟨irrepOfIndex_inj hN,irrepOfIndex_surj hN⟩

/-- **Weyl character formula** everywhere on the genuine maximal
torus. At singular points this denominator-free form holds while the
ordinary character remains the continuous virtual Schur function. -/
theorem weyl_character_formula (hN : 0<N) (k : AlternantIndex N) (t : Torus N) :
    vandermondeDet N t * irrepCharacter (weylIrrepEquiv hN k) t.val =
      alternant (fun i => (k.exp i:ℤ)) t := by
  change vandermondeDet N t * irrepCharacter (irrepOfIndex hN k) t.val = _
  rw [irrepOfIndex_character hN,schurCharacter_alternant hN]

theorem weyl_character_formula_div (hN : 0<N) (k : AlternantIndex N) (t : Torus N)
    (ht : t ∈ regularSet N) :
    irrepCharacter (weylIrrepEquiv hN k) t.val =
      alternant (fun i => (k.exp i:ℤ)) t / vandermondeDet N t := by
  have hn : vandermondeDet N t ≠ 0 := by
    rw [vandermondeDet_apply,Matrix.det_vandermonde_ne_zero_iff]
    exact ht
  exact (eq_div_iff hn).mpr (by rw [mul_comm,weyl_character_formula hN])

/-- **Weyl dimension formula** for every irreducible member of the
classification, including the trivial representation and all ranks. -/
theorem weyl_dimension_formula (hN : 0<N) (k : AlternantIndex N) :
    ((weylIrrepEquiv hN k).dimension : ℂ) =
      (∏ i : Fin N, ∏ j ∈ Ioi i, ((k.exp j : ℂ)-(k.exp i : ℂ))) /
        ∏ i : Fin N, (i.val.factorial:ℂ) := by
  change ((irrepOfIndex hN k).dimension : ℂ) = _
  rw [← irrepCharacter_one,irrepOfIndex_character hN,schurCharacter_dimension hN]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
