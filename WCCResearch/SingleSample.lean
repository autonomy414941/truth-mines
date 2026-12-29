module
public import WCCResearch.CertificateGame

/-!
# One point of the initial data per reply

Test the zeroth-order metric and second form at just one selected point.
Across stages every point in a fixed dense set is tested at every accuracy.
The spacetime tests, witness refinement and basis relations are independent
of the datum at the marked position.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open Slices TopologicalSpace

abbrev Reading := Form × Form
abbrev Record := ℕ → Reading

def record (feet : ℕ → Space) (a : Data) : Record :=
  fun i => (firstField a.datum (feet i), secondField a.datum (feet i))

theorem record_continuous (feet : ℕ → Space) : Continuous (record feet) := by
  apply continuous_pi
  intro i
  have hc := (continuous_readFirst continuous_jet (continuous_const (y := feet i))).prodMk
    (continuous_readSecond continuous_jet (continuous_const (y := feet i)))
  simp only [read_first_jet,read_second_jet] at hc
  exact hc

theorem record_injective {feet : ℕ → Space} (hf : DenseRange feet) :
    Function.Injective (record feet) := by
  intro a b h
  apply data_ext
  · exact hf.equalizer (first_smooth a.datum).continuous (first_smooth b.datum).continuous
      (funext fun i => congrArg Prod.fst (congrFun h i))
  · exact hf.equalizer (second_smooth a.datum).continuous (second_smooth b.datum).continuous
      (funext fun i => congrArg Prod.snd (congrFun h i))

def precision (n : ℕ) : ℝ := 1 / (((Nat.unpair n).2 : ℝ)+1)

def inspect (q : ℕ → Reading) (n r : ℕ) : Set Record :=
  {w | dist (w (Nat.unpair n).1) (q r) < precision n}

theorem inspect_open (q : ℕ → Reading) (n r : ℕ) : IsOpen (inspect q n r) :=
  isOpen_lt ((show Continuous (fun w : Record => w (Nat.unpair n).1) from
    continuous_apply _).dist continuous_const) continuous_const

variable {Y : Type} [MetricSpace Y] {O : ℕ → Set Y} {p : Y → Record} {q : ℕ → Reading}

def expect (q : ℕ → Reading) (O : ℕ → Set Y) (p : Y → Record) (n r : ℕ) :=
  O n ∩ p ⁻¹' inspect q n r

theorem expect_open (q : ℕ → Reading) (ho : ∀ n, IsOpen (O n)) (hp : Continuous p)
    (n r : ℕ) : IsOpen (expect q O p n r) :=
  (ho n).inter ((inspect_open q n r).preimage hp)

omit [MetricSpace Y] in
theorem matches_iff (hq : DenseRange q) (y : Y) (w : Record) :
    (y ∈ ⋂ n, O n ∧ w = p y) ↔
     ∀ n, ∃ r, w ∈ inspect q n r ∧ y ∈ expect q O p n r := by
  constructor
  · rintro ⟨hy,rfl⟩ n
    have hp : 0 < precision n := one_div_pos.mpr
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    obtain ⟨r,hr⟩ := Metric.denseRange_iff.mp hq (p y (Nat.unpair n).1) (precision n) hp
    exact ⟨r,hr,mem_iInter.mp hy n,hr⟩
  · intro h
    refine ⟨mem_iInter.mpr (fun n => (h n).choose_spec.2.1),?_⟩
    funext i
    have hn (k : ℕ) : dist (w i) (p y i) ≤ 1 / ((k:ℝ)+1) + 1 / ((k:ℝ)+1) := by
      obtain ⟨r,h1,_,h2⟩ := h (Nat.pair i k)
      simp only [mem_preimage,inspect,mem_ofPred_eq,precision,Nat.unpair_pair] at h1 h2
      exact (dist_triangle_right _ _ (q r)).trans (add_le_add h1.le h2.le)
    have ht : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hd := le_of_tendsto_of_tendsto tendsto_const_nhds (ht.add ht) (Eventually.of_forall hn)
    exact dist_le_zero.mp (by simpa only [add_zero] using hd)

variable [CompleteSpace Y] [SecondCountableTopology Y]
    {U : Set Data} {d : Atlas U} {m : Marks U} {a : Models U}

theorem claim_iff_single_sample (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    (hdm : TestAtlas d m a) (feet : ℕ → Space) (hq : DenseRange q)
    (ho : ∀ n, IsOpen (O n)) (hp : Continuous p)
    {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b))
    (hrep : ∀ z : U, censored z.val ↔
      ∃ y ∈ ⋂ n, O n, record feet z.val = p y) :
    Claim.weakCosmicCensorship ↔ solvable (record feet) d m (labelPatch b)
      (gate (inspect q) (expect q O p) b) := by
  apply claim_iff_rectangles hu hd glue hdm (record_continuous feet) (inspect_open q)
    (expect_open q ho hp) hb
  intro z
  rw [hrep]
  exact exists_congr fun y => matches_iff hq y _


end Weighted
end TruthMines.Results.WeakCosmicCensorship
