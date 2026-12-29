module

public import TruthMines.Results.WilsonSlabOverlap.Quaternion

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Filter Topology Set
open scoped ENNReal

variable {n : ℕ}

abbrev Pair (n : ℕ) := Field n × Field n

def secondField (p : Pair n) : Field n := refresh p.1 p.2

theorem continuous_secondField : Continuous (secondField (n := n)) := by
  refine continuous_pi fun e => ?_
  change Continuous (fun p : Pair n => if e.2 = 0 ∧ e.1 0 = 0 then p.2 e else p.1 e)
  split_ifs
  · exact (continuous_apply e).comp continuous_snd
  · exact (continuous_apply e).comp continuous_fst

/-- Exchange the two sets of temporal links and retain everything else. -/
def exchange : Pair n →* Pair n where
  toFun p := (refresh p.1 p.2, refresh p.2 p.1)
  map_one' := by ext <;> simp [refresh]
  map_mul' p q := by
    apply Prod.ext <;> funext e <;> simp [refresh] <;> split <;> rfl

theorem exchange_inv : Function.Involutive (exchange (n:=n)) := by
  intro p
  apply Prod.ext <;> funext e <;> simp [exchange, refresh] <;> split_ifs <;> rfl

theorem continuous_exchange : Continuous (exchange (n:=n)) :=
  continuous_secondField.prodMk (continuous_secondField.comp continuous_swap)

variable [NeZero n]

abbrev dg (n : ℕ) [NeZero n] := configHaar 2 (box n)

theorem exchange_haar : MeasurePreserving exchange ((dg n).prod (dg n)) ((dg n).prod (dg n)) := by
  have : Measure.IsHaarMeasure (dg n) := by
    unfold dg configHaar
    infer_instance
  exact MonoidHom.measurePreserving continuous_exchange exchange_inv.surjective rfl

def fiberMass (b : ℝ) (U : Field n) :=
  ∫ V, boltzmannWeight b (refresh U V) ∂dg n

theorem continuous_fiberMass (b : ℝ) : Continuous (fiberMass (n:=n) b) := by
  have h : Continuous (Function.uncurry (fun U W : Field n =>
      boltzmannWeight b (refresh U W))) :=
    (continuous_boltzmannWeight b).comp continuous_secondField
  have hc := continuous_parametric_integral_of_continuous (μ:=dg n) h isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc

theorem fiberMass_pos (b : ℝ) (U : Field n) : 0 < fiberMass b U := by
  have h : Continuous (fun W : Field n => boltzmannWeight b (refresh U W)) :=
    (continuous_boltzmannWeight b).comp (continuous_secondField.comp
      (continuous_const.prodMk continuous_id))
  exact integral_pos_of_integrable_nonneg_nonzero (x:=U) h
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => (boltzmannWeight_pos b _).le) (boltzmannWeight_pos b _).ne'

@[simp] theorem fiberMass_second (b : ℝ) (p : Pair n) :
    fiberMass b (secondField p) = fiberMass b p.1 := by
  apply integral_congr_ae
  refine Eventually.of_forall fun V => congrArg (boltzmannWeight b) ?_
  funext e
  simp [secondField, refresh]
  split_ifs <;> rfl

def replicaDensity (b : ℝ) (p : Pair n) : ℝ :=
  (boltzmannWeight b p.1 / partitionFunction 2 (box n) b) *
  (boltzmannWeight b (secondField p) / fiberMass b p.1)

theorem replicaDensity_continuous (b : ℝ) : Continuous (replicaDensity (n:=n) b) :=
  ((continuous_boltzmannWeight b).comp continuous_fst |>.div_const _).mul
    (((continuous_boltzmannWeight b).comp continuous_secondField).div
      ((continuous_fiberMass b).comp continuous_fst) fun p => (fiberMass_pos b p.1).ne')

theorem replicaDensity_pos (b : ℝ) (p : Pair n) : 0 < replicaDensity b p :=
  mul_pos (div_pos (boltzmannWeight_pos _ _) (partitionFunction_pos _ _ _))
    (div_pos (boltzmannWeight_pos _ _) (fiberMass_pos _ _))

theorem replicaDensity_exchange (b : ℝ) (p : Pair n) :
    replicaDensity b (exchange p) = replicaDensity b p := by
  have h : secondField (exchange p) = p.1 := congrArg Prod.fst (exchange_inv p)
  simp only [replicaDensity, h, show (exchange p).1 = secondField p from rfl, fiberMass_second]
  ring

def replicaLaw (n : ℕ) [NeZero n] (b : ℝ) : Measure (Pair n) :=
  ((dg n).prod (dg n)).withDensity fun p => ENNReal.ofReal (replicaDensity b p)

theorem exchange_law (b : ℝ) : MeasurePreserving exchange (replicaLaw n b) (replicaLaw n b) := by
  have h := measurePreserving_withDensity_pullback (exchange_haar (n:=n))
    (ENNReal.continuous_ofReal.comp (replicaDensity_continuous b)).measurable
  have heq : (ENNReal.ofReal ∘ replicaDensity (n:=n) b) ∘ exchange =
      ENNReal.ofReal ∘ replicaDensity b := by
    ext p
    simp [replicaDensity_exchange]
  rw [heq] at h
  exact h

end TruthMines.Results.WilsonSlabOverlap
