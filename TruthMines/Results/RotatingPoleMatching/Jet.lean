module

public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.GlobalRigidity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation

/-! First prolongation of the stationary centralizer, in a frame orthonormal only
at the pole. Keeping the curvature slots free is important for uniformity. -/
@[expose] public noncomputable section

open Set Filter
open scoped Topology
namespace TruthMines.Results.RotatingPoleMatching

abbrev V := Fin 4 → ℝ
abbrev Mat := Fin 4 → V
abbrev Jet := V × Mat
abbrev Data4 := Mat × V × Mat × (Fin 4 → Fin 4 → Mat)

def eta : Mat := ![![(-1:ℝ),0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]
def generator (k w : ℝ) : Mat :=
  ![![0,k,0,0], ![k,0,0,0], ![0,0,0,-w], ![0,0,w,0]]

/-- Homogeneous constraints with both observations set to zero. -/
def Kernel (d : Data4) (z : Jet) : Prop :=
  z.2 1 0 = 0 ∧ z.2 3 2 = 0 ∧
  (∀ i, ∑ m, d.2.2.1 i m * z.1 m = ∑ m, z.2 i m * d.2.1 m) ∧
  (∀ i j, (∑ m, z.2 m i * d.1 m j) + (∑ m, z.2 m j * d.1 m i) = 0) ∧
  (∀ i j, (∑ m, d.2.2.1 i m * z.2 m j) +
      (∑ n, ∑ m, d.2.1 m * z.1 n * d.2.2.2 i n m j) =
    (∑ m, z.2 i m * d.2.2.1 m j) +
      (∑ n, ∑ m, z.1 m * d.2.1 n * d.2.2.2 i n m j))

private theorem cross_zero {k w a b : ℝ} (hk : k ≠ 0)
    (h : k*a = w*b) (e : k*b = -w*a) : a = 0 ∧ b = 0 := by
  have hp : k^2 + w^2 ≠ 0 := by positivity
  constructor
  · apply (mul_eq_zero.mp (show (k^2+w^2)*a = 0 by linear_combination k*h + w*e)).resolve_left hp
  · apply (mul_eq_zero.mp (show (k^2+w^2)*b = 0 by linear_combination k*e - w*h)).resolve_left hp

set_option maxHeartbeats 800000 in
theorem at_pole {k w : ℝ} (hk : k ≠ 0) (hw : w ≠ 0) (R : Fin 4 → Fin 4 → Mat)
    (z : Jet) (h : Kernel (eta,0,generator k w,R) z) : z = 0 := by
  obtain ⟨v,B⟩ := z
  obtain ⟨h₁,h₂,hv,hs,hc⟩ := h
  simp [Fin.sum_univ_four, generator, eta] at hv hs hc h₁ h₂
  have a := hv 0
  have b := hv 1
  have c := hv 2
  have d := hv 3
  have e := hc 0 2
  have f := hc 1 3
  have l := hc 1 2
  have m := hc 0 3
  simp [hk,hw] at a b c d e f l m
  have u := cross_zero (a := B 1 2) (b := B 0 3) (w := w) hk
    (by linarith only [e]) (by linarith only [f])
  have t := cross_zero (a := B 0 2) (b := B 1 3) (w := w) hk
    (by linarith only [l]) (by linarith only [m])
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [a,b,c,d]
  · change B = 0
    funext i j
    have s := hs i j
    fin_cases i <;> fin_cases j <;> simp at s ⊢ <;> linarith only [s,h₁,h₂,u.1,u.2,t.1,t.2]

private theorem scaled (d : Data4) (z : Jet) (h : Kernel d z) (r : ℝ) : Kernel d (r • z) := by
  obtain ⟨a,b,c,e,f⟩ := h
  refine ⟨by simp [a], by simp [b], ?_, ?_, ?_⟩
  · intro i
    simpa [Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm] using congrArg (r * ·) (c i)
  · intro i j
    simpa [mul_add, Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm] using
      congrArg (r * ·) (e i j)
  · intro i j
    simpa [mul_add, Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm] using
      congrArg (r * ·) (f i j)

private theorem closed_kernel : IsClosed {p : Data4 × Jet | Kernel p.1 p.2} := by
  unfold Kernel
  simp only [ofPred_and, ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro i | apply isClosed_eq <;> fun_prop

/-- The same pair of observations works simultaneously on a full neighborhood.
No common domain for the germs under comparison enters this argument. -/
theorem stable {d : Data4} (h : ∀ z, Kernel d z → z = 0) :
    ∀ᶠ e in 𝓝 d, ∀ z, Kernel e z → z = 0 := by
  have sub : ({d} : Set Data4) ×ˢ Metric.sphere (0 : Jet) 1 ⊆
      {p : Data4 × Jet | Kernel p.1 p.2}ᶜ := by
    rintro ⟨e,z⟩ ⟨he,hz⟩ hz'
    change e = d at he
    subst e
    rw [h z hz'] at hz
    simp at hz
  obtain ⟨u,v,hu,_,hd,hv,huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) closed_kernel.isOpen_compl sub
  filter_upwards [hu.mem_nhds (hd (mem_singleton d))] with e he
  intro z hz
  by_contra hn
  have hm : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : Jet) 1 := by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  exact huv (a := (e,‖z‖⁻¹ • z)) ⟨he,hv hm⟩ (scaled e z hz _)

end TruthMines.Results.RotatingPoleMatching
