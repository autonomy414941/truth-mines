/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ResiduePowers
public import TruthMines.Results.TripleProductBasic.Torus
public import TruthMines.Results.TripleProductBasic.Lift

/-!
# Iwasawa levels for the effective acting group

The long and short diagonal orders determine the four row levels
and the reduced three by three diagonal, before imposing support.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

public lemma countableGL {n : ℕ} : SecondCountableTopology (FinitePlaceGL n v) := by
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) (LocalField v)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → LocalField v))
  exact (GodementJacquet.matrixVal_isOpenEmbedding v n).isEmbedding.secondCountableTopology

public lemma root_order_two (m : Fin 2 → ℤ) : positiveRootOrderSum m = m 1 - m 0 := by
  have hp : positiveRootPairs 2 = {(0,1)} := by decide
  simp [positiveRootOrderSum,hp]

public lemma order_mul (g h : Gamma v) : order v (g*h) = order v g + order v h := by
  simp only [order,Prod.snd_mul,Prod.fst_mul,Pi.mul_apply,map_mul,FinPlace.ord_mul,
    sum_add_distrib]

public lemma grade_mul (g h : Gamma v) : grade v (g*h) = grade v g + grade v h := by
  simp only [grade,order_mul,Prod.snd_mul,toAdd_mul]
  ring

public abbrev Short := ↥(Gn.N 2 (LocalField v))
public structure Level where
  L : B → B → ℤ
  H : B → Fin 2 → ℤ
  t : ℤ

namespace Level

variable (m : Level)

public instance : Countable Level :=
  Function.Injective.countable (f := fun m : Level => (m.L,m.H,m.t)) (by
    rintro ⟨l,h,t⟩ ⟨l',h',t'⟩ he
    simp_all)

@[expose] public def P (i : B) := m.H i 0
@[expose] public def R (i : B) := m.H i 1
@[expose] public def w := (∑ i, m.R i) - m.t
@[expose] public def T : Levels := fun i => -m.P i
@[expose] public def κ : Levels := fun i => m.w + m.P i - m.R i
@[expose] public def gap : Levels := fun i => m.R i - m.P i
@[expose] public def aux := ∑ i, (m.P i + m.R i)
@[expose] public def index := m.aux - 2 * m.t

@[expose] public def diag : Exponents :=
  fun i => ![m.L i 0,m.L i 1 - m.P i,m.L i 2 - m.R i]

@[expose] public def base :=
  Base.read (fun i => (m.T i).toNat) (fun i => (m.κ i).toNat) m.diag

@[expose] public def valid : Prop :=
  (0 : Levels) ≤ m.T ∧ (0 : Levels) ≤ m.κ ∧ m.base.diagonal = m.diag

@[expose] public def torus : Gamma v :=
  (fun i => iwasawaDiagonal v (m.L i),fun i => iwasawaDiagonal v (m.H i),
    Multiplicative.ofAdd m.t)

public lemma order_torus : order v (m.torus v) = m.aux := by
  unfold order aux
  apply sum_congr rfl
  intro i _
  simp only [torus,iwasawaDiagonal,Gn.det_diag,Fin.prod_univ_two,FinPlace.ord_mul,
    FinPlace.ord_zpow,FinPlace.ord_uniformizer,mul_one]
  rfl

public lemma grade_torus : grade v (m.torus v) = m.index := by
  rw [grade,order_torus]
  rfl

end Level

public lemma order_pack (k : KParts v) : order v (pack v k) = 0 :=
  sum_eq_zero fun i _ =>
    GodementJacquet.determinant_order_eq_zero_of_integral v _ (k.2 i).property

public lemma grade_pack (k : KParts v) : grade v (pack v k) = 0 := by
  rw [grade,order_pack]
  change (0 : ℤ) - 2 * 0 = 0
  ring

public lemma decompose (g : Gamma v) : ∃ (u : Uppers v) (h : ShortUppers v)
    (m : Level) (k : KParts v), g = upper v u h * m.torus v * pack v k := by
  choose u L k₃ he using fun i => exists_unipotent_diagonal_hyperspecial v (g.1 i)
  choose h H k₂ hh using fun i => exists_unipotent_diagonal_hyperspecial v (g.2.1 i)
  refine ⟨u,h,⟨L,H,g.2.2.toAdd⟩,(k₃,k₂),Prod.ext (funext he) (Prod.ext (funext hh) ?_)⟩
  change g.2.2 = 1 * g.2.2 * 1
  simp

end Fourier

end TruthMines.Results.TripleProductBasic
