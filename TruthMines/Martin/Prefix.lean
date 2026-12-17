module

public import TruthMines.Martin.Variation
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Approximation by finite prefixes, uniformly on large sets -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


variable {A : Type} [TopologicalSpace A] {B : ℕ → Type} [∀ n, TopologicalSpace (B n)]

structure Reads (T : ∀ n, A → B n) : Prop where
  cont : ∀ n, Continuous (T n)
  mono : ∀ {n m}, n ≤ m → ∀ {x y}, T m x = T m y → T n x = T n y
  sep : ∀ {x y}, (∀ n, T n x = T n y) → x = y

variable {T : ∀ n, A → B n}

theorem Reads.pair (h : Reads T) : Reads (B:=fun n => B n × B n) (fun n => both (T n)) where
  cont n := ((h.cont n).comp continuous_fst).prodMk ((h.cont n).comp continuous_snd)
  mono := by
    intro n m hle x y he
    exact Prod.ext (h.mono hle (congrArg Prod.fst he)) (h.mono hle (congrArg Prod.snd he))
  sep := by
    intro x y he
    exact Prod.ext (h.sep fun n => congrArg Prod.fst (he n))
      (h.sep fun n => congrArg Prod.snd (he n))

theorem reads_trunc : Reads (B:=Block) trunc where
  cont n := continuous_pi fun i => continuous_pi fun k =>
    (continuous_apply k.val).comp (continuous_apply i)
  mono := by
    intro n m h x y he
    funext i j
    exact congrFun (congrFun he i) ⟨j.val, j.isLt.trans_le h⟩
  sep := by
    intro x y he
    funext i k
    exact congrFun (congrFun (he (k+1)) i) ⟨k,by omega⟩

@[fun_prop] theorem measurable_trunc (n : ℕ) : Measurable (trunc n) :=
  (reads_trunc.cont n).measurable

@[fun_prop] theorem measurable_both {C D : Type} [MeasurableSpace C] [MeasurableSpace D]
    {f : C → D} (h : Measurable f) : Measurable (both f) :=
  (h.comp measurable_fst).prodMk (h.comp measurable_snd)

variable [∀ n, T2Space (B n)]

theorem Reads.separate (h : Reads T) (K : Set (A × ℕ)) (hc : IsCompact K)
    (hu : ∀ p ∈ K, ∀ q ∈ K, p.1 = q.1 → p.2 = q.2) :
    ∀ᶠ n in atTop, ∀ p ∈ K, ∀ q ∈ K, T n p.1 = T n q.1 → p.2 = q.2 := by
  let U (n : ℕ) := {w : (A × ℕ) × (A × ℕ) | w.1.2 = w.2.2 ∨ T n w.1.1 ≠ T n w.2.1}
  have ho (n : ℕ) : IsOpen (U n) := by
    have hh : IsOpen {w : (A × ℕ) × (A × ℕ) | w.1.2 = w.2.2} :=
      (isOpen_discrete {z : ℕ × ℕ | z.1 = z.2}).preimage
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    exact hh.union (isClosed_eq ((h.cont n).comp (continuous_fst.comp continuous_fst))
      ((h.cont n).comp (continuous_fst.comp continuous_snd))).isOpen_compl
  have hm : Monotone U := fun _ _ hle _ hw =>
    Or.imp_right (fun hne he => hne (h.mono hle he)) hw
  have hcov : K ×ˢ K ⊆ ⋃ n, U n := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    by_cases he : p.1 = q.1
    · exact mem_iUnion.mpr ⟨0,Or.inl (hu p hp q hq he)⟩
    · obtain ⟨n,hn⟩ := not_forall.mp (mt h.sep he)
      exact mem_iUnion.mpr ⟨n,Or.inr hn⟩
  obtain ⟨n,hn⟩ := (hc.prod hc).elim_directed_cover U ho hcov hm.directed_le
  filter_upwards [eventually_ge_atTop n] with m hle
  intro p hp q hq he
  exact (hm hle (hn (show (p,q) ∈ K ×ˢ K from ⟨hp,hq⟩))).resolve_right (not_not.mpr he)

variable [MeasurableSpace A] [T2Space A] [CompactSpace A] [SecondCountableTopology A]
  [BorelSpace A]

/-- Every natural number valued selector agrees with a lookup by prefix on a
set of arbitrarily high probability. Use inner regularity on its graph. -/
theorem Reads.lookup (h : Reads T) (μ : Measure A) [IsFiniteMeasure μ]
    {f : A → ℕ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ E : Set A, MeasurableSet E ∧ μ.real Eᶜ < ε ∧
      ∀ x ∈ E, ∀ y ∈ E, T n x = T n y → f x = f y := by
  let g (x : A) := (x, f x)
  let G := {p : A × ℕ | f p.1 = p.2}
  have hg : Measurable g := measurable_id.prodMk hf
  have hm : MeasurableSet G := measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
  obtain ⟨K,hK,hc,hε'⟩ := hm.exists_isCompact_sdiff_lt
    (measure_ne_top (μ.map g) _) (ENNReal.ofReal_pos.mpr hε).ne'
  let E := g ⁻¹' K
  have he : μ.real Eᶜ < ε := by
    rw [Measure.map_apply hg (hm.diff hc.measurableSet),
      show g ⁻¹' (G \ K) = Eᶜ by ext; simp [E,G,g]] at hε'
    exact ENNReal.toReal_lt_of_lt_ofReal hε'
  have hu : ∀ p ∈ K, ∀ q ∈ K, p.1 = q.1 → p.2 = q.2 :=
    fun p hp q hq he => (show f p.1 = p.2 from hK hp).symm.trans ((congrArg f he).trans (hK hq))
  filter_upwards [h.separate K hc hu] with n hn
  exact ⟨E,hg hc.measurableSet,he,fun x hx y hy => hn (g x) hx (g y) hy⟩

end TruthMines.Martin
