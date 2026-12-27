module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraphPrice
import Mathlib.Tactic

/-!
# The directed SU(2) product on either periodic wiring

Track time modulo 3s on both boxes and one spatial coordinate modulo
4s. These two displacements force a minimum length of 12s even when
the choice of successor changes from site to site.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph

open _root_.MeasureTheory DriftKernel DriftHaar DirectionalPin Finset

variable {I : Type*} {s b : ℕ}

theorem modStep {m i j k a b : ℕ} (h : i+a ≡ j [MOD m]) (g : j+b ≡ k [MOD m]) :
    i+(a+b) ≡ k [MOD m] := by
  rw [← add_assoc]
  exact (h.add_right b).trans g

theorem modReturn {n i k : ℕ} (h : i+k ≡ i [MOD n]) : n ∣ k :=
  Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' i (by rwa [add_zero]))

structure Wiring (I : Type*) (s b : ℕ) [Fintype I] where
  time : I → ℕ
  x : I → ℕ
  f : I → I
  starts : 0 < s
  capacity : Fintype.card I ≤ 12*s*b
  temporal : ∀ i, time i+1 ≡ time (f i) [MOD 3*s]
  spatial : ∀ i, x i+1 ≡ x (f i) [MOD 4*s]

variable [Fintype I] (W : Wiring I s b)

def Wiring.lengths : Lengths I (12*s) where
  J i j k := 0 < k ∧ W.time i+k ≡ W.time j [MOD 3*s] ∧ W.x i+k ≡ W.x j [MOD 4*s]
  add a b := ⟨Nat.add_pos_left a.1 _,modStep a.2.1 b.2.1,modStep a.2.2 b.2.2⟩
  back h := period W.starts h.1 (modReturn h.2.2) (Or.inl (modReturn h.2.1))

theorem Wiring.priced {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (K : I → C(X × X, ℝ)) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 1)
    (hk : ∀ i, DriftKernel.Path r (μ i) (μ (W.f i)) (K i) 1) :
    Priced (r^(12*s)) b (total μ univ W.f K) := by
  classical
  have hd : 1 < 12*s := by have := W.starts; omega
  apply (prune μ W.lengths hd hr hu univ W.f K (fun _ => 1)
    (fun _ _ => mem_univ _) (fun i _ => ⟨by decide,W.temporal i,W.spatial i⟩)
    (fun i _ => hk i)).toPriced (by omega)
  simpa using W.capacity

structure Spin where
  field : Row
  extra : C(SUN 2, ℝ)
  range : ∀ g, extra g ∈ Set.Icc (0.886:ℝ) 1

def Spin.prob (h : Spin) := changeLaw (law h.field) h.extra

instance (h : Spin) : IsProbabilityMeasure h.prob := perturbed h.field h.range

variable (h : I → Spin) (Y : I → C(SUN 2, Row))

def Wiring.expectation : ℝ :=
  ∫ x, ∏ i, (test (Y i (x (W.f i))) (x i) / (∫ v, test (Y i (x (W.f i))) v ∂(h i).prob))
    ∂Measure.pi (fun i => (h i).prob)

theorem Wiring.priced110 (hy : ∀ i g, ‖Y i g‖ ≤ 0.8) :
    Priced (0.45^(12*s)) b (W.expectation h Y) :=
  W.priced (fun i => (h i).prob) (fun i => channel (h i).prob (Y i)) (by norm_num)
    (by norm_num) (fun i => at110 (H := (h i).field) (h i).range (hy i))

theorem Wiring.priced111 (hy : ∀ i g, ‖Y i g‖ ≤ 0.65) :
    Priced (0.36^(12*s)) b (W.expectation h Y) :=
  W.priced (fun i => (h i).prob) (fun i => channel (h i).prob (Y i)) (by norm_num)
    (by norm_num) (fun i => at111 (H := (h i).field) (h i).range (hy i))

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph
