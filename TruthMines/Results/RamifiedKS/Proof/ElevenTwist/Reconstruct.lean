module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Axes
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Reexpansion

/-!
# Simultaneous Laurent decomposition

The negative part on a given overlap must also be evaluated
on every other disk. Cross terms have no negative coefficients
there, so the projected boundary conditions remain independent.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

variable {ι : Type} [Fintype ι] {c : ι → ℂ} {r : ℂ}

def boundary (c : ι → ℂ) (r : ℂ) (i : ι) (k : Band) := c i + r*p k

def localQ (c : ι → ℂ) (r t : ℂ) (j : ι) := (r/4)/(t - c j)

def outer (c : ι → ℂ) (r : ℂ) (x : ι → A) (t : ℂ) :=
  ∑ j, term (x j) (localQ c r t j)

structure Decomposition (c : ι → ℂ) (r : ℂ) (N : Loops ι →L[ℂ] Loops ι) : Prop where
  parts : ∀ x i, polar (N x i) = polar (x i)
  values : ∀ x i k, ev L k (N x i) =
    outer c r (fun j => polar (x j)) (boundary c r i k)
  disjoint : ∀ i j, i ≠ j → ∀ z : D, kernel (c i-c j) r z.val ∈ U

omit [Fintype ι] in
theorem localQ_same (hr : r ≠ 0) (c : ι → ℂ) (i : ι) (k : Band) :
    localQ c r (boundary c r i k) i = q k := by
  have hp : p k ≠ 0 := fun he => by have h := relation k;rw [he] at h;norm_num at h
  unfold localQ boundary
  rw [add_sub_cancel_left,div_eq_iff (mul_ne_zero hr hp)]
  rw [mul_left_comm,mul_comm (q k),relation]
  ring

omit [Fintype ι] in
theorem localQ_other (c : ι → ℂ) (r : ℂ) (i j : ι) (k : Band) :
    localQ c r (boundary c r i k) j = kernel (c i-c j) r (p k) := by
  unfold localQ boundary kernel
  rw [add_sub_right_comm]

theorem negative_eval (x : L) (k : Band) : ev L k (negative x) = term (polar x) (q k) := by
  rw [negative_add]
  change join (0,polar x) k = (right k).val * extend (polar x).val (right k).val
  rw [join_val]
  simp [extend]; exact Or.inl rfl

abbrev Contributions (ι : Type) := ι → ι → L →L[ℂ] L

def reconstruct (C : Contributions ι) : Loops ι →L[ℂ] Loops ι :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, (C i j).comp (ContinuousLinearMap.proj j)

theorem reconstruct_apply (C : Contributions ι) (x : Loops ι) (i : ι) :
    reconstruct C x i = ∑ j, C i j (x j) := by
  change (∑ j, (C i j).comp (ContinuousLinearMap.proj j : Loops ι →L[ℂ] L)) x = _
  rw [sum_apply]
  rfl

theorem reconstruct_ok (hr : r ≠ 0) (C : Contributions ι)
    (hh : ∀ i j, (i = j → C i j = negative) ∧ (i ≠ j → Spill (c i-c j) r (C i j))) :
    Decomposition c r (reconstruct C) := by
  constructor
  · intro x i
    rw [reconstruct_apply,map_sum,Finset.sum_eq_single i]
    · simp [(hh i i).1 rfl]
    · exact fun j _ hj => ((hh i j).2 hj.symm).regular _
    · simp
  · intro x i k
    rw [reconstruct_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      rw [(hh i i).1 rfl,negative_eval,localQ_same hr]
    · rw [((hh i j).2 hij).values,localQ_other]
  · exact fun i j he => ((hh i j).2 he).inside

theorem decomposition (hc : Function.Injective c) :
    ∀ᶠ r in 𝓝[≠] (0:ℂ), ∃ N, Decomposition c r N := by
  have h : ∀ᶠ r in 𝓝 (0:ℂ), ∀ i j, ∃ C,
      (i = j → C = negative) ∧ (i ≠ j → Spill (c i-c j) r C) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ => ⟨negative,fun _ => rfl,fun e => (e h).elim⟩
    · filter_upwards [spill (sub_ne_zero.mpr (hc.ne h))] with r hr
      obtain ⟨C,e⟩ := hr
      exact ⟨C,fun h' => (h h').elim,fun _ => e⟩
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with r hr he
  choose C H using he
  exact ⟨_,reconstruct_ok hr C H⟩

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
