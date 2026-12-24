module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Concentration

/-!
# Reproduction of evaluation on each section in the fixed degree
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

variable {I : Type} {P : I → V → ℂ} {p : Graph.Points I} {n : ℕ}
variable {r : ℕ → ℕ} {u : ℕ → V} {a : V} {φ : ℕ → Module.Dual ℂ (V → ℂ)}
variable [FiniteDimensional ℂ V] [DiscreteTopology L] {H}

theorem limit_peak (hn : 0 < n) (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (hw : ∀ i, Witness H n (r i) P p (u i) (φ i)) (b : V) :
    Tendsto (fun i => φ i (peak H n b * peak H (r i) (u i))) atTop
      (𝓝 (peak H n b a)) := by
  let f := fun (i : ℕ) (v : L) => coeff H n (r i) b (u i) v *
    φ i (peak H (n+r i) (mix n (r i) (b-v.val) (u i)))
  let M := size H a + 1
  have he := hr.eventually (eventually_ge_atTop n)
  have hsum := (gaussian H (d := (n:ℝ)/6) (by positivity) b).mul_right
    (Real.exp ((n:ℝ)/3*M))
  have hb : ∀ᶠ i in atTop, ∀ v : L, ‖f i v‖ ≤
      Real.exp (-((n:ℝ)/6)*size H (b-v.val)) * Real.exp ((n:ℝ)/3*M) := by
    filter_upwards [he,(((continuous_size H).tendsto a).comp hu).eventually
      (gt_mem_nhds (show size H a < M by unfold M;linarith))] with i hi hm
    intro v
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((hw i).bound _)).trans
      (coeff_bound H hn hi _ _ _ hm.le)
  have h := tendsto_tsum_of_dominated_convergence (g := piece H n b a) (f := f)
    hsum (piece_limit hn hr hu hw b) hb
  apply h.congr'
  filter_upwards [he] with i hi
  exact (probe_product H hn (hn.trans_le hi) (hw i).probed b (u i)).tsum_eq

theorem reproduce (hn : 0 < n) (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (hw : ∀ i, Witness H n (r i) P p (u i) (φ i)) {f : V → ℂ} (hf : f ∈ peaks H n) :
    Tendsto (fun i => φ i (f * peak H (r i) (u i))) atTop (𝓝 (f a)) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b,rfl⟩ := hg
    exact limit_peak hn hr hu hw b
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [add_mul,map_add,Pi.add_apply]
    exact hf.add hg
  | smul c g _ hg =>
    simp only [smul_mul_assoc,map_smul,Pi.smul_apply,smul_eq_mul]
    exact hg.const_mul c

theorem limit_cross (hn : 0 < n) (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (hw : ∀ i, Witness H n (r i) P p (u i) (φ i)) (hP : Full H n P) (j l : I) :
    p j * P l a = p l * P j a := by
  have h (j : I) := reproduce hn hr hu hw (hP.mem j)
  exact tendsto_nhds_unique ((h l).const_mul (p j))
    (((h j).const_mul (p l)).congr' (Eventually.of_forall fun i => (hw i).cross l j))

theorem Full.closed (hP : Full H n P) (hL : Covered L) (hn : Large H n) :
    Graph.ZClosed (coneOf P) := by
  intro p hp
  by_cases h : p = 0
  · exact ⟨0,0,by rw [h,zero_smul]⟩
  obtain ⟨s,hs,ht⟩ := hL
  choose u hu using fun k => hP.witness ⟨s,hs,ht⟩ hn hp h (Nat.succ_pos k) ht
  choose φ hw using fun k => (hu k).2
  obtain ⟨a,_,σ,hσ,e⟩ := hs.tendsto_subseq (fun k => (hu k).1)
  let r := fun i => (σ i+1)*n
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun i => le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hn.1))
      hσ.tendsto_atTop
  have cross (j l : I) := limit_cross (φ := φ ∘ σ) hn.1 hr e (fun i => hw (σ i)) hP j l
  obtain ⟨j,hj⟩ : ∃ j, P j a ≠ 0 := by by_contra! h';exact hP.nonzero hn a (funext h')
  refine ⟨a,p j/P j a,?_⟩
  funext l
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,coord,div_eq_iff hj,cross]

end Theta

end

end TruthMines.MixedRamification
