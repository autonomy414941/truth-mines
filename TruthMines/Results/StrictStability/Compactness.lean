module

public import TruthMines.Results.StrictStability.Trials
public import Mathlib.Topology.Sequences

/-! Compactness in the edge sequence, the 2-adic origins and the
orientation bits. The singular input creates no closure condition. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter Topology

private theorem fixed_limit {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    {f : ℕ → X} {x : X} (h : Tendsto f atTop (𝓝 x)) :
    ∀ᶠ n in atTop, f n = x := by rwa [nhds_discrete,tendsto_pure] at h

private theorem near_limit {f : ℕ → Z} {x : Z} (h : Tendsto f atTop (𝓝 x)) (k : ℕ) :
    ∀ᶠ n in atTop, Near k (f n) x := by
  have ht := (h.sub_const x).norm
  have he : ‖x-x‖ < (↑(2:ℕ):ℝ)^(-(k:ℤ)) := by rw [sub_self,norm_zero]; positivity
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  have hh := (PadicInt.norm_le_pow_iff_mem_span_pow (f n - x) k).mp (le_of_lt hn)
  simpa [Near,Ideal.mem_span_singleton] using hh

variable {E I : Type} {D : Device E I} {M : ℕ}

private theorem coord_limit (a : ℕ → ℕ → E) (e : ℕ → E)
    (h : ∀ t, ∀ᶠ n in atTop, a n t = e t) (i : I) (t : ℕ) :
    ∀ᶠ n in atTop, coord (fun j => D.speed (a n j) i) t = coord (fun j => D.speed (e j) i) t := by
  induction t with
  | zero => simp [coord_zero]
  | succ t ih =>
    filter_upwards [ih,h (t+1)] with n hn he
    rw [coord_succ,coord_succ,hn,he]

private theorem runs_of_limit
    (r : Fin (2^M)) (e : ℕ → E) (x : I → Z) (b : I → ℕ → Bool)
    (φ : ℕ → ℕ) (R : ℕ → Fin (2^M)) (a : ℕ → ℕ → E)
    (X : ℕ → I → Z) (B : ℕ → I → ℕ → Bool)
    (h : ∀ n, Trial D M (φ n) (R n) (a n) (X n) (B n))
    (hφ : Tendsto φ atTop atTop)
    (hr : ∀ᶠ n in atTop, R n = r)
    (he : ∀ t, ∀ᶠ n in atTop, a n t = e t)
    (hx : ∀ i k, ∀ᶠ n in atTop, Near k (X n i) (x i))
    (hb : ∀ i k, ∀ᶠ n in atTop, B n i k = b i k) : D.Runs M := by
  have large (m : ℕ) : ∀ᶠ n in atTop, m ≤ φ n := hφ.eventually (eventually_ge_atTop _)
  refine ⟨r.val,e,?_,?_,?_⟩
  · intro t ht
    obtain ⟨n,hn,hr',he'⟩ := ((large t).and (hr.and (he t))).exists
    have hh := (h n).edge t ht hn
    rw [hr',he'] at hh
    exact hh
  · intro t ht
    obtain ⟨n,hn,hl,hr'⟩ := ((large (t+1)).and ((he t).and (he (t+1)))).exists
    have hh := (h n).glue t ht hn
    rw [hl,hr'] at hh
    exact hh
  intro i
  refine ⟨⟨-x i,b i⟩,?_⟩
  intro t ht j u hu
  change Dir j u (_ - -x i) at hu
  rw [sub_neg_eq_add,add_comm] at hu
  obtain ⟨n,hn,hj,he',hc,hx',hb'⟩ :=
    ((large t).and ((large (j+1)).and ((he t).and ((coord_limit (D := D) a e he i t).and
      ((hx i (j+2)).and (hb i j)))))).exists
  have hh := (h n).obs i t ht hn
  rw [hc,he'] at hh
  have hh' := hh hj (hu.move (hx'.add_right _))
  rw [hb'] at hh'
  exact hh'

theorem Approximates.runs [Finite E] [Finite I] (h : Approximates D M) (hm : 0 < M) :
    D.Runs M := by
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  choose r e x b ht using trials hm h
  let f := fun n => (r n,e n,x n,b n)
  obtain ⟨⟨r₀,e₀,x₀,b₀⟩,φ,hφ,hf⟩ := CompactSpace.tendsto_subseq f
  refine runs_of_limit r₀ e₀ x₀ b₀ φ (r ∘ φ) (e ∘ φ) (x ∘ φ) (b ∘ φ)
    (fun n => ht (φ n)) hφ.tendsto_atTop (fixed_limit hf.fst_nhds) ?_ ?_ ?_
  · intro t
    exact fixed_limit (tendsto_pi_nhds.mp hf.snd_nhds.fst_nhds t)
  · intro i k
    exact near_limit (tendsto_pi_nhds.mp hf.snd_nhds.snd_nhds.fst_nhds i) k
  · intro i j
    exact fixed_limit (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf.snd_nhds.snd_nhds.snd_nhds i) j)

namespace ClockMatrix

theorem states {U : Type} [Fintype U] [DecidableEq U] (A : ClockMatrix U) : Nonempty U := by
  obtain ⟨i,_⟩ := A.witness [false] (by simp)
  exact ⟨i⟩

end ClockMatrix

theorem switches_iff [Fintype E] [Fintype I] [DecidableEq I] {U : Type} [Fintype U] [DecidableEq U]
    (D : Device E I) (A : ClockMatrix U) (hm : 0 < M) :
    StrictlyStable (switches D A M) ↔ ¬D.Runs M := by
  classical
  have : Nonempty U := A.states
  rw [stable_iff_decay]
  exact ⟨fun h k => runs_not_decay A hm k h,fun h => by
    by_contra hn
    exact h ((approximates_of_not_decay D A hm hn).runs hm)⟩

end TruthMines.Results.StrictStability
