module
public import TruthMines.Results.MyersPerryRigidity.ShellCarleman
import Mathlib.Analysis.Calculus.Deriv.ZPow
public import TruthMines.Results.MyersPerryRigidity.StationaryGauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing the wave and transport energies for the actual slot types. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

variable {m : Sym2Field5} {V U K : Set Vec5} {a b d w : Scalar} {L : VecField5}

theorem estimate.add {f g p q : Scalar} (hf : estimate m U f p) (hg : estimate m U g q) :
    estimate m U (fun x => f x + g x) (fun x => p x + q x) := by
  rcases hf with ⟨h₁,h₂,h₃⟩
  rcases hg with ⟨h₄,h₅,h₆⟩
  have he (u v : Scalar) : density m (fun x => u x + v x) = density m u + density m v :=
    funext fun _ => mul_add _ _ _
  rw [estimate,he,he]
  refine ⟨h₁.add h₄,h₂.add h₅,?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₄,integral_add h₂ h₅]
  exact add_le_add h₃ h₆

theorem estimate.sum {α : Type} [Fintype α] {f g : α → Scalar}
    (hf : ∀ i, estimate m U (f i) (g i)) :
    estimate m U (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) := by
  have he (u : α → Scalar) :
      density m (fun x => ∑ i, u i x) = fun X => ∑ i, density m (u i) X := by
    ext
    simp only [density,Finset.mul_sum]
  have hs (i : α) (_ : i ∈ Finset.univ) := (hf i).1
  have ht (i : α) (_ : i ∈ Finset.univ) := (hf i).2.1
  rw [estimate,he,he]
  refine ⟨integrable_finsetSum _ hs,integrable_finsetSum _ ht,?_⟩
  rw [integral_finsetSum _ hs,integral_finsetSum _ ht]
  exact Finset.sum_le_sum fun i _ => (hf i).2.2

structure Components where
  wave : WaveSlot → Scalar
  drift : TransportSlot → Scalar

namespace Components

def size (F : Components) (x : Vec5) : ℝ :=
  (∑ i, |F.wave i x|) + (∑ j, ∑ i, |pderiv5 j (F.wave i) x|) + ∑ i, |F.drift i x|

def source (F : Components) (m : Sym2Field5) (L : VecField5) (x : Vec5) : ℝ :=
  (∑ i, (scalarBox m (F.wave i) x)^2) + ∑ i, (along L (F.drift i) x)^2

def energy (F : Components) (m : Sym2Field5) (w a b d : Scalar) (x : Vec5) : ℝ :=
  (∑ i, waveEnergy m a b (fun z => w z * F.wave i z) x) +
  ∑ i, transportEnergy d (fun z => w z * F.drift i z) x

structure Smooth (F : Components) (V : Set Vec5) : Prop where
  wave : ∀ i, ContDiffOn ℝ ∞ (F.wave i) V
  drift : ∀ i, ContDiffOn ℝ ∞ (F.drift i) V

variable {F : Components}

theorem size_nonneg (F : Components) (x : Vec5) : 0 ≤ F.size x := by
  unfold size
  positivity

theorem source_nonneg (F : Components) (m : Sym2Field5) (L : VecField5) (x : Vec5) :
    0 ≤ F.source m L x := by
  unfold source
  positivity

theorem Smooth.source (hs : Smooth F V) (h : Patch m V) (hl : ContDiffOn ℝ ∞ L V) :
    ContDiffOn ℝ ∞ (F.source m L) V :=
  (ContDiffOn.sum fun i _ => (cd_box h (hs.wave i)).pow 2).add
    (ContDiffOn.sum fun i _ => (Transport.cd_along h hl (hs.drift i)).pow 2)

theorem Smooth.size (hs : Smooth F V) (h : Patch m V) : ContinuousOn F.size V :=
  ((continuousOn_finsetSum _ fun i _ => (hs.wave i).continuousOn.abs).add
    (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun i _ =>
      (cd_deriv h (hs.wave i) j).continuousOn.abs)).add
    (continuousOn_finsetSum _ fun i _ => (hs.drift i).continuousOn.abs)

theorem total (hw : ∀ i, energyBounds m U L w (F.wave i) a b d)
    (hb : ∀ i, energyBounds m U L w (F.drift i) a b d) :
    estimate m U (F.energy m w a b d) (fun x => w x^2 * F.source m L x) := by
  have he : (fun x => w x^2 * F.source m L x) =
      fun x => (∑ i, waveSource m w (F.wave i) x) + ∑ i, transportSource L w (F.drift i) x := by
    ext
    simp only [source,mul_add,Finset.mul_sum,waveSource,transportSource,mul_pow]
  rw [he]
  exact (estimate.sum fun i => (hw i).1).add (estimate.sum fun i => (hb i).2)

/-- Convert the merged component estimate, stated in sum norms, only
on the region where the cutoff fields agree with the originals. -/
theorem squares_le {α : Type} [Fintype α] (u : α → ℝ) :
    (∑ i, u i ^ 2) ≤ (∑ i, |u i|)^2 := by
  rw [sq (∑ i, |u i|),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    (abs_nonneg _)

theorem source_bound {g : MetricField} {G : Set E} {Z : VecField5} {A : Sym2Field5}
    (h : StationaryVacuum g G) (hi : V ⊆ coords ⁻¹' G) (d : Gauge (g ∘ coords) V Z L A)
    (hk : IsCompact K) (hv : K ⊆ V) (ho : IsOpen U)
    (hw : ∀ i, EqOn (F.wave i) (waveField (g ∘ coords) Z A i) U)
    (ht : ∀ i, EqOn (F.drift i) (transportField (g ∘ coords) Z L A i) U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, x ∈ U → F.source (g ∘ coords) L x ≤ C * F.size x^2 := by
  obtain ⟨C,hC,he⟩ := d.compactEstimate h hi hk hv
  refine ⟨C^2,sq_nonneg _,fun x hx hu => ?_⟩
  have hp (i : WaveSlot) (j : I) := pd_congr ho hu (hw i) j
  have hs : F.size x = envelope (g ∘ coords) Z L A x := by
    simp only [size,envelope,fun i => hw i hu,fun i => ht i hu,hp]
  let W := fun i => scalarBox (g ∘ coords) (F.wave i) x
  let B := fun i => along L (F.drift i) x
  have ha : (∑ i, |W i|) + ∑ i, |B i| ≤ C * F.size x := by
    have hw' (i : WaveSlot) := box_congr ho hu (hw i) (g ∘ coords)
    have ht' (i : TransportSlot) (j : I) := pd_congr ho hu (ht i) j
    simpa only [W,B,hs,hw',along,ht'] using
      (show (∑ i, |scalarBox (g ∘ coords) (waveField (g ∘ coords) Z A i) x|) +
        ∑ i, |along L (transportField (g ∘ coords) Z L A i) x| ≤
        C * envelope (g ∘ coords) Z L A x from he x hx)
  rw [← mul_pow]
  refine (add_le_add (squares_le W) (squares_le B)).trans
    (le_trans ?_ (pow_le_pow_left₀ (by positivity) ha 2))
  nlinarith [mul_nonneg (show 0 ≤ ∑ i, |W i| by positivity)
    (show 0 ≤ ∑ i, |B i| by positivity)]

end Components

end Multiplier

end TruthMines.Results.MyersPerryRigidity
