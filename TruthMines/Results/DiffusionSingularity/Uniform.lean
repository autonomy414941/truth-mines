module

public import TruthMines.Results.DiffusionSingularity.Statement
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Set Real

variable {J : Type} [DecidableEq J] [Fintype J]

omit [DecidableEq J] in
lemma mono_smooth (l : List J) : ContDiff ℝ 1 (fun x : J → ℝ => mono x l) := by
  induction l with
  | nil => simpa [mono] using
      (contDiff_const (𝕜 := ℝ) (E := J → ℝ) (n := 1) (c := (1:ℝ)))
  | cons i l ih =>
    simpa [mono] using (contDiff_apply ℝ (fun _ : J => ℝ) i).mul ih

lemma force_smooth (r : Exchange J) (i : J) :
    ContDiff ℝ 1 (fun x => r.force x i) :=
  ((contDiff_const.mul (mono_smooth r.src)).sub
    (contDiff_const.mul (mono_smooth r.dst))).mul contDiff_const

theorem field_smooth (L : List (Exchange J)) : ContDiff ℝ 1 (field L) := by
  apply contDiff_pi.mpr
  intro i
  induction L with
  | nil => simpa [field] using
      (contDiff_const (𝕜 := ℝ) (E := J → ℝ) (n := 1) (c := (0:ℝ)))
  | cons r rs ih => simpa [field] using (force_smooth r i).add ih

def slab (s : ℝ) := Icc (0:ℝ) s ×ˢ Icc (-π) π

lemma compact_slab (s : ℝ) : IsCompact (slab s) := isCompact_Icc.prod isCompact_Icc

def snapshot (u : Evolution J) (p : ℝ × ℝ) := state u p.1 p.2

variable {d : J → ℝ} {L : List (Exchange J)} {T S s : ℝ} {u v : Evolution J}

omit [Fintype J] in
lemma ClassicalSolution.restrict (hu : ClassicalSolution d L T u) (hs : S ≤ T) :
    ClassicalSolution d L S u := by
  have he : Ioo (0:ℝ) S ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hs
  exact ⟨fun i => (hu.continuous i).mono fun _ hp =>
    ⟨⟨hp.1.1,hp.1.2.trans_le hs⟩,hp.2⟩,
    fun i t ht => hu.neumann i t (he ht), fun i t ht => hu.space i t (he ht),
    fun i t ht => hu.pde i t (he ht)⟩

omit [Fintype J] in
lemma ClassicalSolution.onSlab (hu : ClassicalSolution d L T u) (hs : s < T) :
    ContinuousOn (snapshot u) (slab s) := by
  apply continuousOn_pi.mpr
  exact fun i => (hu.continuous i).mono fun _ hp =>
    ⟨⟨hp.1.1,hp.1.2.trans_lt hs⟩,hp.2⟩

def FieldBound (L : List (Exchange J)) (u v : Evolution J) (s K : ℝ) : Prop :=
  ∀ p ∈ slab s, ‖field L (snapshot u p) - field L (snapshot v p)‖ ≤
    K * ‖snapshot u p - snapshot v p‖

lemma FieldBound.symm {K : ℝ} (h : FieldBound L u v s K) : FieldBound L v u s K := by
  intro p hp
  rw [norm_sub_rev,norm_sub_rev (snapshot v p)]
  exact h p hp

lemma field_bound (hu : ClassicalSolution d L T u) (hv : ClassicalSolution d L T v)
    (hs : s < T) : ∃ K : ℝ, 0 ≤ K ∧ FieldBound L u v s K := by
  have h₁ := (compact_slab s).image_of_continuousOn (hu.onSlab hs)
  have h₂ := (compact_slab s).image_of_continuousOn (hv.onSlab hs)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (h₁.union h₂)
    (field_smooth L).locallyLipschitz.locallyLipschitzOn
  refine ⟨K,K.coe_nonneg,fun p hp => ?_⟩
  simpa only [dist_eq_norm] using hK.dist_le_mul _ (.inl ⟨p,hp,rfl⟩) _ (.inr ⟨p,hp,rfl⟩)

omit [DecidableEq J] in
lemma component_le (x : J → ℝ) (i : J) : x i ≤ ‖x‖ := by
  have he := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

omit [DecidableEq J] in
lemma component_eq (x : J → ℝ) (hp : 0 < ‖x‖) : ∃ i, |x i| = ‖x‖ := by
  by_contra! h
  have he : ‖x‖ < ‖x‖ := (pi_norm_lt_iff hp).mpr fun i => by
    apply lt_of_le_of_ne (norm_le_pi_norm x i)
    rw [Real.norm_eq_abs]
    exact h i
  exact (lt_irrefl _ he)

end TruthMines.Results.DiffusionSingularity
