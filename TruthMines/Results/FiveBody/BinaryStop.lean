module

public import TruthMines.Results.FiveBody.ExteriorForces

/-!
# A binary stop forces a definite amount of work

No separation from the other particles is assumed in the conclusion's
hypotheses beyond the triple stopping rule.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma last_descent {T L : ℝ} {S : ℝ → ℝ} (hT : 0 ≤ T) (hs : ContinuousOn S (Icc 0 T))
    (ha : L ≤ S 0) (hb : S T ≤ L) :
    ∃ c ∈ Icc 0 T, S c = L ∧ ∀ t ∈ Icc c T, S t ≤ L := by
  let s := {t | t ∈ Icc 0 T ∧ S t = L}
  have hc : IsCompact s := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hs continuousOn_const) fun _ h => h.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hT hs (show L ∈ Icc _ _ from ⟨hb,ha⟩)
  obtain ⟨c,hh⟩ := hc.exists_isGreatest ⟨t,ht,he⟩
  refine ⟨c,hh.1.1,hh.1.2,?_⟩
  intro u hu
  by_contra! h
  have hsub : Icc u T ⊆ Icc 0 T := Icc_subset_Icc_left (hh.1.1.1.trans hu.1)
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hu.2 (hs.mono hsub)
    (show L ∈ Icc _ _ from ⟨hb,h.le⟩)
  have heq : r = u := le_antisymm ((hh.2 ⟨hsub hr,hr'⟩).trans hu.1) hr.1
  exact h.ne' (heq ▸ hr')

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {i j : ι}

def relativeToPair (hm : ∀ i, 0 < m i) (i j : ι) (x : Config ι) (k : Others i j) :=
  x k - (massesAt hm i j).center (x i) (x j)

def effort (hm : ∀ i, 0 < m i) (i j : ι) (x y : Config ι) :=
  work (fun k : Others i j => m k) (relativeToPair hm i j x) (relativeToPair hm i j y)

def LargeTriple (hm : ∀ i, 0 < m i) (A : ℝ) (i j : ι) :=
  let p := massesAt hm i j
  0 < A ∧ p.hardRadius ≤ A/2 ∧
    (∑ k : Others i j, m k) * (p.total * (3 * p.hardRadius^2 / A^3)) ≤ 1/8

lemma eventually_large_triple (hm : ∀ i, 0 < m i) :
    ∀ᶠ A : ℝ in atTop, ∀ i j, LargeTriple hm A i j :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (massesAt hm i j).eventually_large (fun k : Others i j => m k)

theorem Regular.binary_stop (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T) (hv : 0 < v)
    (hij : i ≠ j) (ha : LargeTriple hm A i j)
    (hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t))
    (h₀ : -(v^2/2) ≤ binding hm (q 0) (u 0) i j)
    (he : binding hm (q T) (u T) i j = -(v^2)) :
    ∃ a ∈ Icc 0 T, (∀ t ∈ Icc a T, binding hm (q t) (u t) i j ≤ -(v^2/2)) ∧
      v^6 ≤ (152 * (massesAt hm i j).total * (massesAt hm i j).hardRadius^2) *
        ∫ t in a..T, effort hm i j (q t) (u t) := by
  obtain ⟨a,hat,h₁,hb⟩ := last_descent hT (h.binding_cont hij) h₀
    (by linarith only [he,sq_nonneg v])
  refine ⟨a,hat,hb,?_⟩
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left hat.1
  have hu := h.mono hsub
  refine (massesAt hm i j).particle_crossing (fun k : Others i j => m k) (fun k => (hm k).le)
    hv ha.1 ha.2.1 ha.2.2 hat.2 (q₁ := fun t => q t i) (q₂ := fun t => q t j)
    (z₁ := fun t => u t i) (z₂ := fun t => u t j) (Q := fun t k => q t k)
    (U := fun t k => u t k) (fun t ht => hu.moves ht i) (fun t ht => hu.moves ht j) ?_ ?_
    (fun t ht k => hu.moves ht k) (fun k => hu.velocity_cont k)
    (fun t ht => (hu.free t ht).ne hij.symm)
    (fun t ht => (hs t (hsub ht)).exterior hv hij ha.2.1 (hb t ht)) hb h₁ he
  · intro t ht
    have hz := hasDerivAt_pi.mp (hu.velocity t ht) i
    rw [force_first hij] at hz
    exact hz
  · intro t ht
    have hz := hasDerivAt_pi.mp (hu.velocity t ht) j
    rw [force_second hij] at hz
    exact hz

end TruthMines.FiveBody
