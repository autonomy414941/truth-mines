module

public import TruthMines.LacunarySeries.Resonance.Derivatives
public import TruthMines.LacunarySeries.Resonance.Ideal

/-!
# Relations between ordinary derivatives

Any choice of derivative orders, with arbitrary repetitions of the
underlying series, admits a prefix description of its full relation
ideal under the corresponding spacing bounds.

For the whole family of derivatives, independence reduces to linear
independence of one and the values alone.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

open MvPolynomial

variable {ι : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {b : ι → ℕ → PeriodComplex} {D : ι → ℕ}

/-- The coefficient of `z ^ u k` in the derivative of order `l` at `z`. -/
def derivativeDigit (z : ℂ) (hz : z ∈ points) (u : ℕ → ℕ) (b : ℕ → PeriodComplex)
    (l k : ℕ) : PeriodComplex :=
  (⟨z,algebraic_period hz.1⟩ : PeriodComplex)⁻¹ ^ l * b k * (u k).descFactorial l

/-- All relations between a selection of derivatives, over the iterated
curve-period field. One can repeat series to include any number of
derivative orders for each. -/
theorem derivative_relation_ideal (hz : ∀ i, z i ∈ points)
    (hu : ∀ i, Hadamard (u i) (ρ i)) (hb : ∀ i, (Set.range (b i)).Finite)
    (hsep : Spacing z u D) :
    RingHom.ker (aeval (R := PeriodComplex)
      (fun i => iteratedDeriv (D i) (fun x => alphabetValue x (u i) (b i)) (z i))) =
      Ideal.span {p : MvPolynomial ι PeriodComplex |
        ∃ (I : Finset ι) (c : ι → PeriodComplex) (a : PeriodComplex),
          p = (∑ i ∈ I, c i • X i) - C a ∧
            prefixCondition z u (fun i => derivativeDigit (z i) (hz i) (u i) (b i) (D i)) I c a} := by
  let s (i : ι) := (⟨z i,algebraic_period (hz i).1⟩ : PeriodComplex)⁻¹
  let q (i : ι) := jet (s i) (b i) (D i)
  have he (i : ι) : derivativeDigit (z i) (hz i) (u i) (b i) (D i) = digits (u i) (q i) := by
    funext k
    simp [derivativeDigit,digits,q,jet,s,descPochhammer_eval_eq_descFactorial]
  rw [funext he,funext (fun i => derivative_eq (hu i) (hb i) (hz i) (D i))]
  exact weighted_relation_ideal hz hu (fun i => jet_finite _ (hb i) _) (fun i => jet_degree _ _ _)
    hsep

private theorem scaled_record (G : Filter ℝ) (z : ℂ) (u : ℕ → ℕ)
    (b : ℕ → PeriodComplex) (s : PeriodComplex) (l : ℕ) :
    levelRecord G z u (jet s b l) l = s ^ l • seriesRecord G z u b := by
  simp only [levelRecord,jet_top,seriesRecord,smul_record,record_eq]
  constructor
  · rw [alphabetValue,alphabetValue,← tsum_mul_left]
    exact tsum_congr fun k => by push_cast; rw [mul_assoc]
  · refine Eventually.of_forall fun t => ?_
    dsimp only [alphabetPrefix]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    split <;> simp [mul_assoc]

private theorem records_of_values (G : Filter ℝ)
    (h : LinearIndependent PeriodComplex
      (fun i : Option ι => i.elim 1 (fun j => alphabetValue (z j) (u j) (b j)))) :
    LinearIndependent PeriodComplex (withOne fun i => seriesRecord G (z i) (u i) (b i)) := by
  apply LinearIndependent.of_comp (LinearMap.fst PeriodComplex ℂ (Germ G ℂ))
  convert h using 1
  funext i
  cases i <;> rfl

private theorem orders (hz : ∀ i, z i ∈ points)
    (hu : ∀ i, Hadamard (u i) (ρ i)) (hb : ∀ i, (Set.range (b i)).Finite)
    (hsep : Spacing z u D)
    (hl : ∀ l, LinearIndependent PeriodComplex (withOne
      fun i : {i // D i = l} => seriesRecord ⊥ (z i) (u i) (b i))) :
    AlgebraicIndependent PeriodComplex
      (fun i => iteratedDeriv (D i) (fun x => alphabetValue x (u i) (b i)) (z i)) := by
  let s (i : ι) := (⟨z i,algebraic_period (hz i).1⟩ : PeriodComplex)⁻¹
  have hn (i : ι) : s i ≠ 0 := inv_ne_zero (show (⟨z i,algebraic_period (hz i).1⟩ :
    PeriodComplex) ≠ 0 from fun e => (hz i).2.1 (congrArg Subtype.val e))
  let q (i : ι) := jet (s i) (b i) (D i)
  have hi : Independent ⊥ z u q D := by
    intro l
    have he (i : {i // D i = l}) : levelRecord ⊥ (z i) (u i) (q i) l =
        s i ^ l • seriesRecord ⊥ (z i) (u i) (b i) := by
      unfold q
      rw [i.property,scaled_record]
    rw [funext he]
    exact scale_independent (hl l) _ fun i => pow_ne_zero _ (hn i)
  rw [funext (fun i => derivative_eq (hu i) (hb i) (hz i) (D i))]
  exact hi.algebraicIndependent hz hu (fun i => jet_finite _ (hb i) _) (fun i => jet_degree _ _ _)
    hsep bot_le (fun _ _ => eventually_bot) (fun i _ h k => (jet_degree _ _ _ k).trans_lt h)

/-- Including all orders starting with zero, joint algebraic independence
is equivalent to linear independence of the values together with one. -/
theorem derivatives_iff (hz : ∀ i, z i ∈ points)
    (hu : ∀ i, Hadamard (u i) (ρ i)) (hb : ∀ i, (Set.range (b i)).Finite)
    (hsep : ∀ d : ℕ, Spacing z u (fun _ => d)) :
    AlgebraicIndependent PeriodComplex (fun p : ι × ℕ =>
      iteratedDeriv p.2 (fun x => alphabetValue x (u p.1) (b p.1)) (z p.1)) ↔
      LinearIndependent PeriodComplex
        (fun i : Option ι => i.elim 1 (fun j => alphabetValue (z j) (u j) (b j))) := by
  constructor
  · intro h
    apply independent_with_one
    simpa only [Function.comp_def,iteratedDeriv_zero] using h.comp
      (fun i => (i,0)) (fun _ _ he => congrArg Prod.fst he)
  · intro h
    have hs : Spacing (z ∘ Prod.fst) (u ∘ Prod.fst) (Prod.snd (α := ι) (β := ℕ)) :=
      fun i j => hsep i.2 i.1 j.1
    refine orders (b := b ∘ Prod.fst) (fun i => hz i.1) (fun i => hu i.1)
      (fun i => hb i.1) hs ?_
    intro l
    let f (i : {p : ι × ℕ // p.2 = l}) := i.val.1
    exact linear_restrict (records_of_values ⊥ h) (g := f)
      fun i j he => Subtype.ext (Prod.ext he (i.property.trans j.property.symm))

end TruthMines.LacunarySeries.Resonance
