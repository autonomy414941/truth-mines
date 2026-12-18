module

public import TruthMines.HardSquareMixing.Uniqueness

/-!
# Infinite-volume laws in cylinder coordinates

A law records the probability of *each exact occupation pattern* on each
finite set. The DLR identity allows arbitrary finite observations outside the
region being resampled. This makes no translation-invariance or purity
assumption on a candidate law.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing
noncomputable section

open Filter Topology

abbrev Law := Region → Region → ℝ

def expectation (P : Law) (K : Region) (f : Observable) :=
  ∑ I ∈ configurations K, P K I * f I

structure Gibbs (a : Site → ℝ) (P : Law) : Prop where
  nonnegative : ∀ K I, 0 ≤ P K I
  support : ∀ K I, I ∉ configurations K → P K I = 0
  total : ∀ K, ∑ I ∈ configurations K, P K I = 1
  consistent : ∀ K S, K ⊆ S → ∀ f, Reads K f → expectation P K f = expectation P S f
  dlr : ∀ U B, Surrounds U B → ∀ f, Reads (U ∪ B) f →
    expectation P (U ∪ B) f = expectation P B (onShell a U B f)

variable {a : Site → ℝ} {K V I J : Region} {P : Law} {f : Observable}

def pattern (K I J : Region) : ℝ := if J ∩ K = I then 1 else 0

lemma reads_pattern (K I : Region) : Reads K (pattern K I) := by
  intro J
  simp [pattern,Finset.inter_assoc]

def upperLaw (a : Site → ℝ) (K I : Region) := phase a true (pattern K I)

lemma configuration_inter (h : J ∈ configurations V) (K : Region) : J ∩ K ∈ configurations K :=
  mem_configurations.mpr ⟨Finset.inter_subset_right,
    (mem_configurations.mp h).2.mono Finset.inter_subset_left⟩

lemma pattern_decomposition (a : Site → ℝ) (V : Region) (h : Reads K f) :
    (∑ I ∈ configurations K, average a V (pattern K I) * f I) = average a V f := by
  simp only [average,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  simp only [mass,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J hj
  rw [Finset.sum_eq_single_of_mem (J ∩ K) (configuration_inter hj _)]
  · simp only [pattern,ite_true,mul_one]
    rw [← h J]
  · intro I _ hn
    simp [pattern,Ne.symm hn]

lemma expectation_upper (ha : 0 ≤ a) (h : Reads K f) :
    expectation (upperLaw a) K f = phase a true f := by
  have t := tendsto_finsetSum (configurations K) (fun I _ =>
    ((reads_pattern K I).limit ha true).mul_const (f I))
  simp_rw [pattern_decomposition a _ h] at t
  exact tendsto_nhds_unique t (h.limit ha true)

/-- Existence in cylinder coordinates also holds for nonuniform fields. -/
theorem gibbs_upper (ha : 0 ≤ a) : Gibbs a (upperLaw a) where
  nonnegative := by
    intro K I
    apply ge_of_tendsto ((reads_pattern K I).limit ha true)
    filter_upwards with V
    rw [← average_const ha V 0]
    apply average_le ha
    intro J _
    unfold pattern
    split <;> simp
  support := by
    intro K I hi
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun V => ?_)
    have e : mass a V (pattern K I) = 0 := by
      apply Finset.sum_eq_zero
      intro J hj
      have hn : J ∩ K ≠ I := fun he => hi (he ▸ configuration_inter hj K)
      simp [pattern,hn]
    simp [average,e]
  total := by
    intro K
    have h : Reads K (fun _ => 1) := fun _ => rfl
    have e : phase a true (fun _ => 1) = 1 := by
      simp_rw [phase,average_const ha]
      exact tendsto_const_nhds.limUnder_eq
    simpa [expectation] using (expectation_upper ha h).trans e
  consistent := by
    intro K S hs f h
    rw [expectation_upper ha h,expectation_upper ha (h.enlarge hs)]
  dlr := by
    intro U B hs f hf
    rw [expectation_upper ha hf,expectation_upper ha (reads_shell a U B f)]
    exact hs.phase_eq ha hf _

lemma expectation_pattern (h : Gibbs a P) (K I : Region) :
    expectation P K (pattern K I) = P K I := by
  unfold expectation
  have e : ∀ J ∈ configurations K, P K J * pattern K I J =
      if J = I then P K J else 0 := by
    intro J hj
    rw [pattern, Finset.inter_eq_left.mpr (mem_configurations.mp hj).1]
    split <;> simp
  rw [Finset.sum_congr rfl e,Finset.sum_ite_eq']
  split
  · rfl
  · exact (h.support K I ‹_›).symm

lemma Gibbs.bound (h : Gibbs a P) {r : ℝ} (hc : ∀ I ⊆ K, f I ≤ r) :
    expectation P K f ≤ r := by
  calc
    _ ≤ ∑ I ∈ configurations K, P K I * r := Finset.sum_le_sum fun I hi =>
      mul_le_mul_of_nonneg_left (hc _ (mem_configurations.mp hi).1) (h.nonnegative K I)
    _ = r := by rw [← Finset.sum_mul,h.total,one_mul]

lemma Gibbs.of_limit (h : Gibbs a P) (hf : Reads K f) {r : ℝ}
    (ht : Tendsto (fun V => average a V f) atTop (𝓝 r)) : expectation P K f ≤ r := by
  by_contra! hlt
  obtain ⟨s,hs,hs'⟩ := exists_between hlt
  obtain ⟨D,hd⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 _ hs)
  let U := (K ∪ D) ∪ D.biUnion near
  let B := U.biUnion near \ U
  have hsurr : Surrounds U B :=
    ⟨Finset.disjoint_left.mpr fun _ hu hb => (Finset.mem_sdiff.mp hb).2 hu,
      fun v hv w hw hn => Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,hn⟩⟩
  have hk : K ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hk' : K ⊆ U ∪ B := hk.trans Finset.subset_union_left
  apply hs'.not_ge
  rw [h.consistent K _ hk' f hf,h.dlr _ _ hsurr _ (hf.enlarge hk')]
  apply h.bound
  intro I _
  let J := I ∩ B
  have hj : D ⊆ allowed U J := by
    intro v hv
    refine mem_allowed.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hv),?_⟩
    intro w hw hn
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v,hv,near_symm hn⟩))
  have he : (fun X => f (X ∪ J)) = f := by
    funext X
    have eq : (X ∪ J) ∩ K = X ∩ K := by
      ext v
      have hdis : v ∈ J → v ∈ K → False := fun hv hv' =>
        Finset.disjoint_left.mp hsurr.disjoint (hk hv') (Finset.mem_inter.mp hv).2
      simp only [Finset.mem_inter,Finset.mem_union]
      tauto
    exact (hf _).trans ((congrArg f eq).trans (hf X).symm)
  change average a (allowed U J) (fun X => f (X ∪ J)) ≤ s
  rw [he]
  exact (hd _ hj).le

theorem unique_of_convergence (ha : 0 ≤ a)
    (hc : ∀ K f, Reads K f → ∃ r : ℝ, Tendsto (fun V => average a V f) atTop (𝓝 r)) :
    ∃! P : Law, Gibbs a P := by
  have eq (P : Law) (h : Gibbs a P) (K : Region) (f : Observable) (hf : Reads K f)
      (r : ℝ) (ht : Tendsto (fun V => average a V f) atTop (𝓝 r)) :
      expectation P K f = r := by
    have hl := ht.neg
    have hn : Tendsto (fun V => average a V (fun I => -f I)) atTop (𝓝 (-r)) := by
      simpa only [average_neg] using hl
    have e := h.of_limit hf.neg hn
    simp only [expectation,mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] at e
    exact le_antisymm (h.of_limit hf ht) e
  refine ⟨upperLaw a,gibbs_upper ha,?_⟩
  intro P h
  funext K I
  obtain ⟨r,ht⟩ := hc K _ (reads_pattern K I)
  rw [← expectation_pattern h,← expectation_pattern (gibbs_upper ha)]
  exact (eq P h _ _ (reads_pattern K I) r ht).trans
    (eq _ (gibbs_upper ha) _ _ (reads_pattern K I) r ht).symm

end
end TruthMines.HardSquareMixing
