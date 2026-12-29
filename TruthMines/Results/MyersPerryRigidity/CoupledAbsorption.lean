module
public import TruthMines.Results.MyersPerryRigidity.InnerEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coupled wave-transport absorption on a full shell. The cutoff sources
on its outer part are fixed before the weight varies. -/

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

namespace Components

variable {V K T U : Set Vec5} {m : Sym2Field5} {R : Scalar} {F : Components} {L : VecField5}

/-- A common growing lower bound and one separating weight level. -/
def unboundedEstimates (F : Components) (m : Sym2Field5) (U T : Set Vec5)
    (R : Scalar) (L : VecField5) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ (l : ℝ) (w σ a b d : Scalar), 0 < l ∧ ContDiffOn ℝ ∞ w U ∧
    weightLaw U w σ R ∧
    (∀ x ∈ U, x 0 = 0 → Coercive k (σ x) (a x) (b x) (d x) ∧
      (x ∈ T → l ≤ w x^2) ∧ (x ∉ T → w x^2 ≤ l)) ∧
    estimate m U (F.energy m w a b d) (fun x => w x^2 * F.source m L x)

theorem Smooth.restrict (hs : Smooth F V) (hi : U ⊆ V) : Smooth F U :=
  ⟨fun i => (hs.wave i).mono hi,fun i => (hs.drift i).mono hi⟩

/-- There is no differentiated cutoff error in the inner region. -/
private theorem inner_bound {k C D l w s r c E : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hd : 0 < D) (he : 0 ≤ E) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hw : l ≤ w^2) (ha : r ≤ C*s) (hb : c^2 ≤ D)
    (h : (k+C)*D * (w^2*s) ≤ c^2*E) :
    k*l*s + w^2*r ≤ E + l*r := by
  have h₁ : (k+C)*(w^2*s) ≤ E := by
    apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc,mul_comm D]
    exact h.trans (mul_le_mul_of_nonneg_right hb he)
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hl.le hr))
  have h₂ := mul_le_mul_of_nonneg_left ha (sq_nonneg w)
  have h₃ := mul_le_mul_of_nonneg_left hw (mul_nonneg hk.le hs)
  linarith only [h₁,h₂,h₃]

/-- The two shell geometries use the same absorption argument. Smooth
sources are needed on the signed compact set, while the coupled
pointwise inequality is needed only where the cutoff is one. -/
theorem vanish (h : Patch m V) (hk : IsCompact K) (hi : K ⊆ V)
    (hu : IsOpen U) (huv : U ⊆ V) (ht : IsOpen T) (htu : T ⊆ U)
    (hK : ∀ x ∈ U, x 0 = 0 → x ∈ K)
    (hr : ContDiffOn ℝ ∞ R V) (hl : ContDiffOn ℝ ∞ L V) (hs : Smooth F V)
    (hpde : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, x ∈ T → F.source m L x ≤ C * F.size x^2)
    (he : F.unboundedEstimates m U T R L) :
    ∀ X ∈ embed04CLM ⁻¹' T, F.size (embed04CLM X) = 0 := by
  obtain ⟨C,hC,hp⟩ := hpde
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (((continuous_cost h hr).pow 2).mono hi)
  let D := |B|+1
  have hd : 0 < D := by unfold D; positivity
  have hb (x) (hx : x ∈ K) : cost m R x ^ 2 ≤ D := by
    have ha := hB x hx
    change ‖cost m R x ^ 2‖ ≤ B at ha
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at ha
    exact ha.trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))
  let err := ∫ X in embed04CLM ⁻¹' U, density m (F.source m L) X
  have hbnd (k : ℝ) (hk' : 0 < k) :
      k * (∫ X in embed04CLM ⁻¹' T, density m (fun x => F.size x ^ 2) X) ≤ err := by
    obtain ⟨l,w,σ,a,b,d,hl',hw,hw',hpt,hE⟩ := he ((k+C)*D) (by positivity)
    apply estimate.inner h hk hi hu ht htu hK ((hs.size h).pow 2)
      (hs.source h hl).continuousOn hl' hE
    · intro x hx h0 hxt
      have hxK := hK x hx h0
      obtain ⟨hco,hlo,_⟩ := hpt x hx h0
      exact inner_bound hk' hl' hd (F.energy_nonneg m w hco)
        (sq_nonneg _) (F.source_nonneg m L x) (hlo hxt) (hp x hxK hxt) (hb x hxK)
        (size_square (h.restrict hu huv) hx (hs.restrict huv) hw hw' hco)
    · intro x hx h0 hxt
      obtain ⟨hco,_,hle⟩ := hpt x hx h0
      exact (mul_le_mul_of_nonneg_right (hle hxt) (F.source_nonneg m L x)).trans
        (le_add_of_nonneg_left (F.energy_nonneg m w hco))
  intro X hx
  exact sq_eq_zero_iff.mp (vanish_on_section h hk hi ht (fun y hy => hK y (htu hy))
    ((hs.size h).pow 2) (fun _ => sq_nonneg _) hbnd X hx)

end Components

end Multiplier

end TruthMines.Results.MyersPerryRigidity
