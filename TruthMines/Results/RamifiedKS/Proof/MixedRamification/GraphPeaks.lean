module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.TripleWave
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.NormalGeneration

/-!
# Periodization on the graph of addition
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

def sortIndex (L : Submodule ℤ V) : L × (L.prod L) ≃ (L × L) × L where
  toFun p := let x := splitPeriods L p.2; (x,p.1+(x.1+x.2))
  invFun p := (p.2-(p.1.1+p.1.2),(splitPeriods L).symm p.1)
  left_inv p := by simp
  right_inv p := by simp

def tensor3 (f g h : V → ℂ) (x : V × V) := f x.1 * g x.2 * h (x.1+x.2)

variable [FiniteDimensional ℂ V] [DiscreteTopology L] {n : ℕ}

theorem triple_peak (hn : 0 < n) (a b c : V) (x : V × V) :
    HasSum (fun v : L => weight H n a b c v *
      peak (triple H) n (onto a b (c-v.val)) x)
      (tensor3 (peak H n a) (peak H n b) (peak H n c) x) := by
  have f := (summable_piece H hn a x.1).norm
  have g := (summable_piece H hn b x.2).norm
  have h := summable_piece H hn c (x.1 + x.2)
  rw [tensor3,peak,peak,tsum_mul_tsum_of_summable_norm f g]
  refine collect (summable_mul_of_summable_norm f g) h (sortIndex L)
    (A := weight H n a b c) (B := fun v => piece (triple H) n (onto a b (c-v.val)) x) ?_
  intro v w
  obtain ⟨⟨r,s⟩,rfl⟩ := (splitPeriods L).symm.surjective w
  exact triple_piece H n a b c x.1 x.2 v r s

theorem triple_probe (hn : 0 < n) {φ : Module.Dual ℂ ((V × V) → ℂ)}
    (hφ : φ ∈ probes (V × V)) (a b c : V) :
    HasSum (fun v : L => weight H n a b c v *
      φ (peak (triple H) n (onto a b (c-v.val))))
      (φ (tensor3 (peak H n a) (peak H n b) (peak H n c))) := by
  have e := probe_sum hφ (f := fun v : L => weight H n a b c v •
    peak (triple H) n (onto a b (c-v.val))) (g := tensor3 (peak H n a) (peak H n b)
    (peak H n c)) (triple_peak H hn a b c)
  simpa only [map_smul,smul_eq_mul] using e

theorem triple_section (hn : 0 < n) (a b c : V) :
    tensor3 (peak H n a) (peak H n b) (peak H n c) ∈ sections (triple H) n := by
  constructor
  · intro x
    have he (z : V × V) : gauge (triple H) n z *
        tensor3 (peak H n a) (peak H n b) (peak H n c) z =
        (gauge H n z.1 * peak H n a z.1) * (gauge H n z.2 * peak H n b z.2) *
        (gauge H n (z.1+z.2) * peak H n c (z.1+z.2)) := by
      unfold gauge tensor3
      rw [triple_size,mul_add,mul_add,exp_add,exp_add]
      ring
    simp_rw [he]
    have h₁ : AnalyticAt ℂ (fun z : V × V => z.1) x :=
      (ContinuousLinearMap.fst ℂ V V).analyticAt x
    have h₂ : AnalyticAt ℂ (fun z : V × V => z.2) x :=
      (ContinuousLinearMap.snd ℂ V V).analyticAt x
    exact (((analytic_peak H hn a _).comp h₁).fun_mul
      ((analytic_peak H hn b _).comp h₂)).fun_mul
      ((analytic_peak H hn c _).comp (h₁.add h₂))
  · intro x w
    obtain ⟨⟨r,s⟩,rfl⟩ := (splitPeriods L).symm.surjective w
    change tensor3 _ _ _ (x + (r.val,s.val)) = factor (triple H) n (r.val,s.val) x * _
    have e := onto_factor H n r.val s.val (r.val+s.val) x.1 x.2
    rw [show onto r.val s.val (r.val+s.val) = (r.val,s.val) by simp [onto]] at e
    rw [tensor3,Prod.fst_add,Prod.snd_add,peak_shift,peak_shift,add_add_add_comm,
      show r.val+s.val = (r+s : L).val from rfl,peak_shift,Submodule.coe_add,e,tensor3]
    ring

theorem tensor3_mem (hL : Covered L) (hn : 0 < n) (a b c : V) :
    tensor3 (peak H n a) (peak H n b) (peak H n c) ∈ peaks (triple H) n := by
  have := discrete_pair L
  refine detect (triple H) hL.pair (peaks_le _ hn) (triple_section H hn a b c) ?_
  intro φ hφ he
  have hz (z : V × V) : φ (peak (triple H) n z) = 0 := he (peak_mem _ _ z)
  rw [← (triple_probe H hn hφ a b c).tsum_eq]
  simp [hz]

end Theta

end

end TruthMines.MixedRamification
