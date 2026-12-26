module

public import TruthMines.Results.LacunarySeries.Resonance.Roots
public import TruthMines.Results.LacunarySeries.Resonance.Levels

/-!
# Dilation of polynomial weights

Changing from a power to its root multiplies the exponents by a
fixed integer `m`. The polynomial variable must be divided by `m`.
Consequently the Taylor record of order `l` is multiplied by
`m⁻ˡ`, the same factor for its value and all its prefixes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

namespace Dilation

variable {z w : ℂ} (d : Dilation z w) {u : ℕ → ℕ} {q : ℕ → Weight}

def transform (u : ℕ → ℕ) (q : ℕ → Weight) (k : ℕ) : Weight :=
  C (d.ξ ^ u k) * (q k).comp (C (d.m : PeriodComplex)⁻¹ * X)

theorem finite_transform (u : ℕ → ℕ) (hq : (Set.range q).Finite) :
    (Set.range (d.transform u q)).Finite := by
  refine (d.finite.image2
    (fun x p => C x * p.comp (C (d.m : PeriodComplex)⁻¹ * X)) hq).subset ?_
  rintro _ ⟨k,rfl⟩
  exact ⟨_,Set.mem_range_self (u k),_,Set.mem_range_self k,rfl⟩

theorem degree (u : ℕ → ℕ) (q : ℕ → Weight) (k : ℕ) :
    (d.transform u q k).natDegree ≤ (q k).natDegree := by
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp,natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr d.pos.ne')),
    natDegree_X,mul_one]

theorem translate (u : ℕ → ℕ) (q : ℕ → Weight) (k l : ℕ) :
    shifted (d.transform u q k) (d.support u k) l =
      d.ξ ^ u k * (shifted (q k) (u k) l * (d.m : PeriodComplex)⁻¹ ^ l) := by
  let c := (d.m : PeriodComplex)⁻¹
  have he : (C c * X).comp (X + C (d.support u k : PeriodComplex)) =
      (X + C (u k : PeriodComplex)).comp (C c * X) := by
    rw [mul_comp,C_comp,X_comp,add_comp,X_comp,C_comp,mul_add,← map_mul,support,
      Nat.cast_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr d.pos.ne')]
  rw [shifted,transform,taylor_mul,taylor_C,coeff_C_mul,taylor_apply,comp_assoc,he,
    ← comp_assoc,comp_C_mul_X_coeff]
  rfl

theorem level (G : Filter ℝ) (u : ℕ → ℕ) (q : ℕ → Weight) (l : ℕ) :
    levelRecord G w (d.support u) (d.transform u q) l =
      ((d.m : PeriodComplex)⁻¹ ^ l) • levelRecord G z u q l := by
  have he (k : ℕ) :
      (shifted (d.transform u q k) (d.support u k) l : ℂ) * w ^ d.support u k =
        (((d.m : PeriodComplex)⁻¹ ^ l : PeriodComplex) : ℂ) *
          ((shifted (q k) (u k) l : ℂ) * z ^ u k) := by
    rw [d.translate,support,pow_mul,congrArg (· ^ u k) d.eq,mul_pow]
    push_cast
    ring
  unfold levelRecord seriesRecord
  rw [smul_record,record_eq]
  constructor
  · rw [alphabetValue,alphabetValue,← tsum_mul_left]
    exact tsum_congr he
  · refine Eventually.of_forall fun t => ?_
    dsimp only [alphabetPrefix]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [he,support,Nat.cast_mul,d.cut t]
    simp only [mul_le_mul_iff_right₀ (Nat.cast_pos.mpr d.pos),mul_ite,mul_zero]

end Dilation

theorem levelRecord_zero (G : Filter ℝ) (z : ℂ) (u : ℕ → ℕ) (q : ℕ → Weight) :
    levelRecord G z u q 0 = seriesRecord G z u (digits u q) := by
  simp only [levelRecord,shifted,taylor_coeff_zero]
  rfl

theorem Dilation.value {z w : ℂ} (d : Dilation z w) (u : ℕ → ℕ) (q : ℕ → Weight) :
    weightedValue w (d.support u) (d.transform u q) = weightedValue z u q := by
  have he := d.level ⊥ u q 0
  rw [levelRecord_zero,levelRecord_zero,pow_zero,one_smul] at he
  exact congrArg Prod.fst he

variable {ι : Type} {z w : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {q : ι → ℕ → Weight} {D L : ι → ℕ} {G : Filter ℝ}

theorem scale_independent {y : ι → Records G}
    (hy : LinearIndependent PeriodComplex (withOne y)) (c : ι → PeriodComplex)
    (hc : ∀ i, c i ≠ 0) :
    LinearIndependent PeriodComplex (withOne (fun i => c i • y i)) := by
  let m (i : Option ι) : PeriodComplexˣ := i.elim 1 (fun j => Units.mk0 _ (hc j))
  convert hy.units_smul m using 1
  funext i
  cases i with
  | none => exact (one_smul PeriodComplex (1 : Records G)).symm
  | some i => rfl

theorem Independent.dilate (h : Independent G z u q L) (f : ∀ i, Dilation (z i) (w i)) :
    Independent G w (fun i => (f i).support (u i))
      (fun i => (f i).transform (u i) (q i)) L := by
  intro l
  simp_rw [Dilation.level]
  exact scale_independent (h l) _ fun i =>
    pow_ne_zero l (inv_ne_zero (Nat.cast_ne_zero.mpr (f i).pos.ne'))

theorem Spacing.dilate (h : Spacing z u D) (f : ∀ i, Dilation (z i) (w i)) :
    Spacing w (fun i => (f i).support (u i)) D := by
  intro i j hij d hd hD C
  simp_rw [Dilation.size]
  exact h i j ((f i).related.trans (hij.trans (f j).related.symm)) d hd hD C

theorem Independent.algebraicIndependent (hl : Independent G z u q L)
    (hz : ∀ i, z i ∈ points)
    (hu : ∀ i, Hadamard (u i) (ρ i))
    (hq : ∀ i, (Set.range (q i)).Finite)
    (hd : ∀ i k, (q i k).natDegree ≤ D i)
    (hsep : Spacing z u D) (hG : G ≤ atTop) (ha : ∀ i, Avoids G (z i) (u i))
    (hL : Levels q L) :
    AlgebraicIndependent PeriodComplex (fun i => weightedValue (z i) (u i) (q i)) := by
  apply algebraicIndependent_of_finite_type
  intro I hI
  let := hI.fintype
  obtain ⟨w,⟨f⟩,hs⟩ := common_roots (ι := I) (fun i => hz i)
  have he := ((hl.comp Subtype.val_injective).dilate f).normalized (fun i => (f i).mem) hs
    (fun i => (f i).gaps (hu i)) (fun i => (f i).finite_transform _ (hq i))
    (fun i k => ((f i).degree _ _ _).trans (hd i k)) ((hsep.comp Subtype.val).dilate f)
    hG (fun i => (f i).avoids (ha i))
    (fun i j h k => ((f i).degree _ _ _).trans_lt (hL i j h k))
  simp only [Dilation.value] at he
  exact he

end TruthMines.LacunarySeries.Resonance
