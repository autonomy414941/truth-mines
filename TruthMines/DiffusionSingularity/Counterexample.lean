module

public import TruthMines.DiffusionSingularity.Balance
public import TruthMines.DiffusionSingularity.Blowup
public import TruthMines.DiffusionSingularity.Unique

@[expose] public noncomputable section

namespace TruthMines.DiffusionSingularity

open Site Filter Topology Set Real
open scoped ContDiff

theorem species_card : Fintype.card Species = 14 := by decide

private lemma not_empty (n : ℕ) {L : List (Exchange Species)}
    (hf : ∀ p : Coord, p.n = n → ∀ i, field L (fun j => X j p) i = F i p) :
    L ≠ [] := by
  rintro rfl
  have he := hf ⟨n,1,1,1⟩ rfl low
  change (0:ℝ) = (Form.K 1).residual 1 ⟨n,1,1,1⟩ at he
  rw [for_const] at he
  simp [base,c,h,gap,b,z,a] at he
  nlinarith [exponent_pos n]

theorem no_continuation {n : ℕ} {L : List (Exchange Species)}
    (hu : ClassicalSolution diff L finish (trajectory n))
    {T : ℝ} (hT : finish < T) (v : Evolution Species)
    (h0 : ∀ i x, x ∈ Icc (-π) π → v i 0 x = trajectory n i 0 x) :
    ¬ ClassicalSolution diff L T v := by
  intro hv
  have hx : (0:ℝ) ∈ Icc (-π) π := ⟨by linarith [pi_pos],pi_pos.le⟩
  have he : (fun t => trajectory n low t 0) =ᶠ[𝓝[<] finish] fun t => v low t 0 := by
    filter_upwards [Ioo_mem_nhdsLT finish_pos] with t ht
    exact (congrFun (classical_unique (hv.restrict hT.le) hu diff_pos h0
      (show t ∈ Ico 0 finish from ⟨ht.1.le,ht.2⟩) hx) low).symm
  have hc : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[<] finish)
      (𝓝[cylinder T] (finish,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Tendsto (fun t => t) (𝓝[<] finish) (𝓝 finish) from
      nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT finish_pos] with t ht
    exact ⟨⟨ht.1.le,ht.2.trans hT⟩,hx⟩
  have hf := (hv.continuous low (finish,0) ⟨⟨finish_pos.le,hT⟩,hx⟩).tendsto.comp hc
  exact not_tendsto_nhds_of_tendsto_atTop ((trajectory_blowup n).congr' he) _ hf

/-- Finite-time interior blowup in a homogeneous, detailed-balanced
mass-action system with constant positive diffusivities. The data are
smooth, strictly positive, and Neumann compatible. Even a classical
solution without a sign requirement cannot exist past time 1/16. -/
theorem detailed_balance_blowup :
    ∃ (d e : Species → ℝ) (N : ℕ) (L : List (Exchange Species)) (u : Evolution Species),
      Fintype.card Species = 14 ∧ (∀ i, 0 < d i) ∧ (∃ i j, d i ≠ d j) ∧
      Detailed L e ∧ ComplexBalanced L e ∧ L ≠ [] ∧
      (∀ r ∈ L, counts r.src ≠ counts r.dst ∧ r.src.length = N ∧ r.dst.length = N) ∧
      Compatible (fun i => u i 0) ∧ ClassicalSolution d L (1/16) u ∧
      (∀ i t x, t < 1/16 → ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => u i q.1 q.2) (t,x)) ∧
      (∀ i t x, t ∈ Ico 0 (1/16) → 0 < u i t x) ∧
      (∃ i, Tendsto (fun t => u i t 0) (𝓝[<] (1/16)) atTop) ∧
      ∀ T : ℝ, 1/16 < T → ∀ v : Evolution Species,
        (∀ i x, x ∈ Icc (-π) π → v i 0 x = u i 0 x) → ¬ ClassicalSolution d L T v := by
  obtain ⟨n,e,L,he,hl,hf⟩ := network
  have hD : Detailed (effective L) e :=
    ⟨he, fun r hr => (hl r (mem_effective.mp hr).1).1⟩
  have hp (r) (hr : r ∈ effective L) := (hl r (mem_effective.mp hr).1).2
  have hF (p : Coord) (hn : p.n = n) (i : Species) :
      field (effective L) (fun j => X j p) i = F i p :=
    (effective_field _ _ _).trans (hf p hn i)
  have hc := trajectory_classical n _ hp hF
  exact ⟨diff,e,order n+1,effective L,trajectory n,species_card,diff_pos,
    ⟨low,slot (.inl .drive),by norm_num [diff]⟩,hD,hD.complex,not_empty n hF,
    fun r hr => ⟨(mem_effective.mp hr).2,hp r hr⟩,initial_compatible n,hc,
    fun i _ _ ht => trajectory_smooth n i ht,
    fun i _ x ht => trajectory_pos n x ht.2 ht.1 i,
    ⟨low,trajectory_blowup n⟩,fun _ hT => no_continuation hc hT⟩

end TruthMines.DiffusionSingularity
