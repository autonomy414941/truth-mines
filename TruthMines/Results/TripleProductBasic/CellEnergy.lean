/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupValue
import Mathlib.Tactic.FinCases

/-!
# The squared norm as a sum over integral cells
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
## All six Iwasawa orbits and their joint mass
-/

section

open TruthMines.Core.MeasureTheory.InverseCoset

attribute [local instance] countableT orbit_sigma

variable {n : ℕ}

@[expose] public def chamber (e : B → Fin n → ℤ) : Set (B → LeftUnipotentQuotient n v) :=
  Set.univ.pi fun i => iwasawaQuotientOrbit v (e i)

public lemma chamber_measurable (e : B → Fin n → ℤ) : MeasurableSet (chamber v e) :=
  (measurableSet_pi Set.countable_univ).mpr <|
    .inl fun i _ => (isOpen_iwasawaQuotientOrbit v (e i)).measurableSet

public lemma chamber_mass (e : B → Fin n → ℤ) :
    (Measure.pi fun _ => leftUnipotentQuotientMeasure n v) (chamber v e) =
      Q v (∑ i, -positiveRootOrderSum (e i)) := by
  rw [chamber,Measure.pi_pi,← Q_sum]
  exact prod_congr rfl fun i _ => orbit_volume v (e i)

public lemma chamber_iff (u : B → ↥(Gn.N n (LocalField v))) (e e' : B → Fin n → ℤ)
    (k : B → ↥(finitePlaceIntegralSubgroup n v)) :
    (fun i => leftUnipotentProjection v ((u i).val * iwasawaDiagonal v (e i) * (k i).val))
      ∈ chamber v e' ↔ e = e' := by
  have hb (i : B) : leftUnipotentProjection v ((u i).val * iwasawaDiagonal v (e i) * (k i).val)
      ∈ iwasawaQuotientOrbit v (e i) := by
    refine (mem_iwasawaQuotientOrbit_iff _ _ _).mpr ⟨k i,?_⟩
    rw [mul_assoc,leftUnipotentProjection,inverseCoset_subgroup_mul]
  rw [chamber,Set.mem_univ_pi]
  refine ⟨fun h => funext fun i => ?_,fun h => h ▸ hb⟩
  by_contra hn
  exact Set.disjoint_left.mp ((iwasawaQuotientOrbit_partition v).1 hn) (hb i) (h i)

namespace Level

variable (m : Level)

@[expose] public def modulus :=
  (∑ i, -positiveRootOrderSum (m.L i)) + ∑ i, -positiveRootOrderSum (m.H i)

@[expose] public def block : Set (BaseFlags v) :=
  chamber v m.L ×ˢ (chamber v m.H ×ˢ {Multiplicative.ofAdd m.t})

@[expose] public def cell : Set (Gamma v) := projection v ⁻¹' m.block v

public lemma block_measurable : MeasurableSet (m.block v) :=
  (chamber_measurable v _).prod ((chamber_measurable v _).prod (measurableSet_singleton _))

public lemma push : MeasurePreserving (projection v) (flagMeasure v) (projected v) := by
  simpa only [mul_one] using project_shift v 1

public lemma cell_measurable : MeasurableSet (m.cell v) :=
  (m.block_measurable v).preimage (push v).measurable

public lemma cell_mass : flagMeasure v (m.cell v) = Q v m.modulus := by
  rw [cell,(push v).measure_preimage (m.block_measurable v).nullMeasurableSet,projected,
    block,Measure.prod_prod,Measure.prod_prod,Measure.count_singleton,mul_one,
    chamber_mass,chamber_mass,← Q_add,modulus]

public lemma mem_cell (u : Uppers v) (h : ShortUppers v) (k : KParts v) (m' : Level) :
    upper v u h * m.torus v * pack v k ∈ m'.cell v ↔ m = m' := by
  rcases m with ⟨l,s,t⟩
  rcases m' with ⟨l',s',t'⟩
  have ht : 1 * Multiplicative.ofAdd t * 1 = Multiplicative.ofAdd t' ↔ t = t' := by
    simp only [one_mul,mul_one,Multiplicative.ofAdd.injective.eq_iff]
  exact ((chamber_iff v u l l' k.1).and ((chamber_iff v h s s' k.2).and ht)).trans
    (by simp)

end Level

end

/-!
## Discrete mass formula for spherical waves
-/

section

open scoped Function

variable {v}

public lemma cell_partition (v : FinPlace K) :
    Pairwise (Disjoint on (fun m : Level => m.cell v)) ∧
      (⋃ m : Level, m.cell v) = Set.univ := by
  constructor
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro g ha hb
    obtain ⟨u,h,m,k,rfl⟩ := decompose v g
    exact hab (((m.mem_cell v u h k a).mp ha).symm.trans ((m.mem_cell v u h k b).mp hb))
  · apply Set.eq_univ_of_forall
    intro g
    obtain ⟨u,h,m,k,rfl⟩ := decompose v g
    exact Set.mem_iUnion.mpr ⟨m,(m.mem_cell v u h k m).mpr rfl⟩

public lemma integral_spherical {f : Gamma v → ℝ≥0∞}
    (hN : ∀ (u : Uppers v) (h : ShortUppers v) g, f (upper v u h * g) = f g)
    (hK : ∀ (k : KParts v) g, f (g * pack v k) = f g) :
    (∫⁻ g, f g ∂flagMeasure v) = ∑' m : Level, Q v m.modulus * f (m.torus v) := by
  have h := lintegral_iUnion (μ := flagMeasure v) (fun m => Level.cell_measurable v m)
    (cell_partition v).1 (f := f)
  rw [(cell_partition v).2,Measure.restrict_univ] at h
  refine h.trans (tsum_congr fun m => ?_)
  rw [mul_comm,← m.cell_mass,← setLIntegral_const]
  apply setLIntegral_congr_fun (m.cell_measurable v)
  intro g hg
  obtain ⟨u,s,a,k,rfl⟩ := decompose v g
  obtain rfl := (a.mem_cell v u s k m).mp hg
  rw [hK,hN]

namespace Wave

variable {χ : Scale v} {f : Gamma v → ℂ} (hf : Wave χ f)
  (hk : ∀ (k : KParts v) g, f (g * pack v k) = f g)
include hk

public lemma layer_pack (r : ℤ) (k : KParts v) (g : Gamma v) :
    layer v r f (g * pack v k) = layer v r f g := by
  simp only [layer,grade_mul,grade_pack,add_zero,fiberMass,← mul_assoc,hk]

include hf in
public lemma norm_spherical : squareNorm v f =
    ∑' m : Level, Q v m.modulus * layer v 0 f (m.torus v) := by
  rw [hf.square_formula]
  exact integral_spherical (hf.layer_upper 0) (layer_pack hk 0)

end Wave

end

/-!
## The unrestricted integral levels and the grade-zero slice
-/

namespace Level

variable (x : Base) (p : ℤ)

@[expose] public def total := ∑ i, (x.κ i : ℤ)
@[expose] public def low (i : B) : ℤ := -(x.T i : ℤ)
@[expose] public def high (i : B) : ℤ := low x i - p - x.κ i

/-- The unrestricted similitude levels of the group integral. -/
@[expose] public def fromChart : Level where
  L i := ![x.diagonal i 0,x.diagonal i 1 + low x i,x.diagonal i 2 + high x p i]
  H i := ![low x i,high x p i]
  t := (∑ i, high x p i) + p

public lemma chart_P (i : B) : (fromChart x p).P i = low x i := rfl
public lemma chart_R (i : B) : (fromChart x p).R i = high x p i := rfl

public lemma chart_w : (fromChart x p).w = -p := by
  rw [w]
  change (∑ i, high x p i) - ((∑ i, high x p i) + p) = _
  abel

public lemma chart_index : (fromChart x p).index = total x + p := by
  rw [index,aux,sum_add_distrib]
  change (∑ i, low x i) + (∑ i, high x p i) - 2 * ((∑ i, high x p i) + p) = _
  simp only [high,total,Fin.sum_univ_three]
  ring

public lemma chart_diag : (fromChart x p).diag = x.diagonal := by
  funext i j
  fin_cases j <;> simp [diag,fromChart,P,R]

public lemma chart_T (i : B) : (fromChart x p).T i = (x.T i : ℤ) := by
  simp only [T,chart_P,low,neg_neg]

public lemma chart_k (i : B) : (fromChart x p).κ i = (x.κ i : ℤ) := by
  rw [κ,chart_w,chart_P,chart_R,high]
  ring

public lemma chart_base : (fromChart x p).base = x := by
  simp only [base,chart_T,chart_k,Int.toNat_natCast,chart_diag,Base.read_diagonal]

public lemma chart_valid : (fromChart x p).valid := by
  refine ⟨fun i => ?_,fun i => ?_,by rw [chart_base,chart_diag]⟩
  · rw [chart_T]
    exact Int.natCast_nonneg _
  · rw [chart_k]
    exact Int.natCast_nonneg _

@[expose] public def levelOf (a : Base × ℤ) := fromChart a.1 a.2

public lemma chart_inj : Function.Injective levelOf := by
  apply Function.LeftInverse.injective (g := fun m => (m.base,-m.w))
  intro a
  simp only [levelOf,chart_base,chart_w,neg_neg]

variable {m : Level}

public lemma chart_back (h : m.valid) : fromChart m.base (-m.w) = m := by
  have hn (i) : low m.base i = m.P i := by
    change -((m.T i).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (h.1 i),T,neg_neg]
  have hr (i) : high m.base (-m.w) i = m.R i := by
    have he : (m.base.κ i : ℤ) = m.w + m.P i - m.R i :=
      Int.toNat_of_nonneg (h.2.1 i)
    rw [high,hn,he]
    ring
  have hL : (fromChart m.base (-m.w)).L = m.L := by
    funext i j
    fin_cases j <;> simp [fromChart,h.2.2,diag,hn,hr]
  have hH : (fromChart m.base (-m.w)).H = m.H := by
    funext i j
    fin_cases j <;> simp [fromChart,hn,hr,P,R]
  have ht : (fromChart m.base (-m.w)).t = m.t := by
    simp only [fromChart,hr]
    rw [w]
    abel
  have he := congr (congr (congrArg Level.mk hL) hH) ht
  exact he

/-- Grade zero picks out a single chart frequency. -/
@[expose] public def resolve := fromChart x (-total x)

public lemma resolve_index : (resolve x).index = 0 := by
  rw [resolve,chart_index,add_neg_cancel]

public lemma resolve_base : (resolve x).base = x := chart_base _ _

public lemma resolve_valid : (resolve x).valid := chart_valid _ _

public lemma resolve_inj : Function.Injective resolve :=
  Function.LeftInverse.injective resolve_base

public lemma resolve_back (h : m.valid) (hi : m.index = 0) : resolve m.base = m := by
  have he := chart_index m.base (-m.w)
  rw [chart_back h,hi] at he
  rw [resolve,show total m.base = m.w by omega,chart_back h]

end Level

/-!
## Cancellation of orbit mass, squared amplitude and additive Jacobian
-/

section

@[expose] public def cost (x : Base) : ℤ :=
  x.mass + ∑ i, (2 * (x.a i : ℤ) + 4 * x.b i)

@[expose] public def energyAt (f : Section v) (x : Base) (z : Free v) : ℝ≥0∞ :=
  energy (f x 1 z.1 z.2)

@[expose] public def term (f : Section v) (x : Base) : ℝ≥0∞ :=
  Q v (-cost x) * ∫⁻ z, energyAt v f x z ∂freeMeasure v

variable {v}

public lemma energyAt_measurable {f : Section v} (hs : smooth v f) (x : Base) :
    Measurable (energyAt v f x) :=
  energy_measurable ((hs x).continuous.comp
    (continuous_const.prodMk (continuous_id (X := Free v)))).measurable

namespace Level

variable (m : Level)

public lemma root_identity (h : m.valid) :
    m.modulus + (m.degree + ((∑ i, m.gap i) + m.w)) = -cost m.base := by
  have ha (i : B) : m.L i 0 = -((m.base.a i : ℤ) + m.base.b i) :=
    congrFun (congrFun h.2.2.symm i) 0
  have hb (i : B) : m.L i 2 = (m.base.b i : ℤ) + m.R i :=
    sub_eq_iff_eq_add.mp (congrFun (congrFun h.2.2.symm i) 2)
  have ht (i) : (m.base.T i : ℤ) = -m.P i := Int.toNat_of_nonneg (h.1 i)
  have hk (i) : (m.base.κ i : ℤ) = m.κ i := Int.toNat_of_nonneg (h.2.1 i)
  have hn (i) : -positiveRootOrderSum (m.H i) = m.P i - m.R i := by
    rw [root_order_two,neg_sub,P,R]
  simp only [modulus,hn,root_order_three,ha,hb,degree,aux,gap,w,cost,Base.mass,
    Nat.cast_add,ht,hk,Fin.sum_univ_three]
  ring

public lemma amplitude_integral {f : Section v} (hs : smooth v f) (h : m.valid) :
    Q v m.modulus * (∫⁻ z, energy (m.amplitude v f z) ∂freeMeasure v) =
      term v f m.base := by
  have hc := change_measure v m.gap m.w
  have hm := energyAt_measurable hs m.base
  simp only [amplitude,ite_eq_left h,energy_scale]
  change Q v m.modulus * (∫⁻ z, Q v m.degree * energyAt v f m.base (change v m.gap m.w z)
    ∂freeMeasure v) = _
  rw [lintegral_const_mul _ (by exact hm.comp hc.measurable),hc.lintegral_comp hm,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc (Q v m.degree),← Q_add,
    ← mul_assoc,← Q_add,m.root_identity h,term]

end Level

end

/-!
## The squared norm of the basic vector in chart coordinates
-/

section

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
  (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
include hb hf

public lemma generator_torus (m : Level) :
    layer v 0 (generator v b) (m.torus v) =
      if m.index = 0 then (∫⁻ z, energy (m.amplitude v f z) ∂freeMeasure v) else 0 := by
  have hh (z) : generator v b (input v z * m.torus v) = m.amplitude v f z := by
    have hp : pack v 1 = 1 := rfl
    simpa only [hp,mul_one] using m.generator_input hb hf z 1
  simp only [layer,Level.grade_torus,fiberMass,hh]

/-- No loss or overcount in the norm on the stabilizer quotient. -/
public lemma generator_norm (hs : smooth v f) :
    squareNorm v (generator v b) = ∑' x, term v f x := by
  rw [(generator_wave hb hf).norm_spherical (generator_compact hb hf)]
  simp_rw [generator_torus hb hf]
  rw [← Level.resolve_inj.tsum_eq]
  · refine tsum_congr fun x => ?_
    simp only [Level.resolve_index,ite_true,
      Level.amplitude_integral _ hs (Level.resolve_valid x),Level.resolve_base]
  · intro m hm
    by_cases hi : m.index = 0
    · by_cases h : m.valid
      · exact ⟨m.base,Level.resolve_back h hi⟩
      · simp [Function.mem_support,Level.amplitude,h,hi,energy_zero] at hm
    · simp [Function.mem_support,hi] at hm

end

end Fourier

end TruthMines.Results.TripleProductBasic
