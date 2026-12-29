/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagMeasure
public import TruthMines.Results.TripleProductBasic.Frames
public import TruthMines.Results.TripleProductBasic.Torus
import Mathlib.Tactic.FinCases

/-!
# Effective group coordinates and short rows
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

/-!
## Iwasawa levels for the effective acting group

The long and short diagonal orders determine the four row levels
and the reduced three by three diagonal, before imposing support.
-/

section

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

end

/-!
## The four additive coordinates of the unipotent quotient

These and the three first roots are additive under multiplication
in the full upper group.
-/

section

variable {v}

@[expose] public def start (u : Uppers v) : LocalField v := ∑ i, (u i).val.val 0 1

public lemma upper_mul (u u' : Uppers v) (h h' : ShortUppers v) :
    upper v (u*u') (h*h') = upper v u h * upper v u' h' := by
  apply Prod.ext rfl
  exact Prod.ext rfl (one_mul _).symm

public lemma short_entry (u : Short v) {i j : Fin 2} (hle : j ≤ i) :
    u.val.val i j = if i = j then 1 else 0 := by
  rw [(Gn.mem_N u.val).mp u.property hle,Matrix.one_apply]

public lemma short_mul (h h' : ShortUppers v) (i : B) :
    short (h*h') i = short h i + short h' i := by
  change ((h i).val.val * (h' i).val.val) 0 1 = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,short_entry (h i) (le_refl 0),
    short_entry (h' i) (le_refl 1)]
  simp [short,add_comm]

public lemma start_mul (u u' : Uppers v) : start (u*u') = start u + start u' := by
  simp only [start,Pi.mul_apply,Upper.first,sum_add_distrib]

public lemma free_mul (u u' : Uppers v) (h h' : ShortUppers v) :
    free (u*u') (h*h') = free u h + free u' h' := by
  apply Prod.ext
  · funext i
    simp only [free,Prod.fst_add,Pi.add_apply,Pi.sub_apply,lastRoot,Pi.mul_apply,Upper.second,
      short_mul]
    abel
  · simp only [free,Prod.snd_add,short_mul,sum_add_distrib]

public lemma short_det (u : Short v) : Gn.det u.val = 1 := by
  apply Units.ext
  change u.val.val.det = 1
  rw [Matrix.det_fin_two,short_entry u (le_refl 0),short_entry u (le_refl 1),
    short_entry u (by decide : (0 : Fin 2) ≤ 1)]
  simp

public lemma order_upper (u : Uppers v) (h : ShortUppers v) :
    order v (upper v u h) = 0 := by
  simp only [order,upper,short_det,FinPlace.ord_one,sum_const_zero]

public lemma grade_upper (u : Uppers v) (h : ShortUppers v) :
    grade v (upper v u h) = 0 := by
  rw [grade,order_upper]
  change (0 : ℤ) - 2 * 0 = 0
  ring

@[expose] public def unip (z : LocalField v) : Short v := by
  refine ⟨line v z,?_⟩
  rw [← Whittaker.Exhaustion.longestInversion_eq_upperUnipotent]
  exact (Whittaker.Genericity.upperUnipotentRoot (by decide : (0 : Fin 2) < 1) z).property

public lemma unip_entry (z : LocalField v) : (unip z).val.val 0 1 = z := by
  change Matrix.transvection (0 : Fin 2) 1 z 0 1 = z
  simp [Matrix.transvection]

public lemma input_exists (z : Free v) : ∃ u h,
    input v z = upper v u h ∧ start u = 0 ∧ free u h = z := by
  let s : Triple v := Pi.single 0 z.2
  let u : Uppers v := fun i => Upper.translate (z.1 i + s i)
  let h : ShortUppers v := fun i => unip (s i)
  refine ⟨u,h,rfl,?_,?_⟩
  · simp [start,u,Upper.translate_first]
  · have hf : short h = s := funext fun i => unip_entry _
    have hl : lastRoot u = z.1 + s := funext fun i => Upper.translate_second _
    simp [free,hf,hl,s]

end

/-!
## The short blocks in the tensor coordinates

The three first-row contributions produce the separate tips.
Their other terms all contribute to the same last coordinate.
-/

section

variable {v}

public lemma power_add (v : FinPlace K) (a b : ℤ) :
    power v (a+b) = power v a * power v b := by rw [power,zpow_add]; rfl

public lemma power_zero (v : FinPlace K) : power v 0 = 1 := by simp [power]

public lemma power_neg (v : FinPlace K) (a : ℤ) : power v (-a) = (power v a)⁻¹ := by
  rw [power,zpow_neg,Units.val_inv_eq_inv_val]
  rfl

public lemma power_ne (v : FinPlace K) (a : ℤ) : power v a ≠ 0 := Units.ne_zero _

namespace Level

variable (m : Level) (h : ShortUppers v) (k : KParts v)

@[expose] public def rotate : Rotation v := (k.2,1)

@[expose] public def shortMatrix (i : B) : FinitePlaceGL 2 v :=
  (h i).val * iwasawaDiagonal v (m.H i) * (k.2 i).val

public lemma short_row (i : B) (j : Fin 2) :
    ((m.shortMatrix h k i)⁻¹).val j 0 =
      ((k.2 i)⁻¹).val.val j 0 * power v (m.T i) := by
  rw [shortMatrix,mul_inv_rev,mul_inv_rev,iwasawaDiagonal,← map_inv]
  change (((k.2 i)⁻¹).val.val * (Matrix.diagonal
    (fun l => ((v.uniformizer ^ m.H i l)⁻¹).val) * ((h i)⁻¹).val.val)) j 0 = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_mul,Matrix.diagonal_mul,
    short_entry ((h i)⁻¹) (le_refl 0),short_entry ((h i)⁻¹) (by decide : (0 : Fin 2) ≤ 1)]
  simp [T,P,power]

public lemma short_low (i : B) (j : Fin 2) :
    (m.shortMatrix h k i).val 1 j = power v (m.R i) * (k.2 i).val.val 1 j := by
  change ((h i).val.val * Matrix.diagonal (fun l => power v (m.H i l)) *
    (k.2 i).val.val) 1 j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.mul_diagonal,Matrix.mul_diagonal,
    short_entry (h i) (by decide : (0 : Fin 2) ≤ 1),short_entry (h i) (le_refl 1)]
  simp [R]

public lemma short_high (i : B) (j : Fin 2) :
    (m.shortMatrix h k i).val 0 j = power v (m.R i) *
      (power v (m.P i - m.R i) * (k.2 i).val.val 0 j +
        short h i * (k.2 i).val.val 1 j) := by
  change ((h i).val.val * Matrix.diagonal (fun l => power v (m.H i l)) *
    (k.2 i).val.val) 0 j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.mul_diagonal,Matrix.mul_diagonal,
    short_entry (h i) (le_refl 0)]
  have he : power v (m.P i) = power v (m.R i) * power v (m.P i - m.R i) := by
    rw [← power_add,add_sub_cancel]
  change (if (0 : Fin 2) = 0 then 1 else 0) * power v (m.P i) * _ +
    short h i * power v (m.R i) * _ = _
  rw [ite_eq_left rfl,he]
  ring

public lemma short_product (a : Corner) (i : B) :
    (∏ j, (m.shortMatrix h k j).val (tip i j) (a j)) =
      power v (∑ j, m.R j) * (power v (m.P i - m.R i) *
        tensorMatrix v (rotate k) (tip i) a +
        short h i * tensorMatrix v (rotate k) top a) := by
  rw [Fin.sum_univ_three,power_add,power_add]
  fin_cases i <;> simp [tensorMatrix,rotate,Fin.prod_univ_three,tip,top,short_high,short_low] <;>
    ring

end Level

end

end Fourier

end TruthMines.Results.TripleProductBasic
