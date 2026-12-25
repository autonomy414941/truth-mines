module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import TruthMines.Core.Probability.StatMech.Percolation.Subcritical

/-!
# The Duminil-Copin–Tassion differential inequality

Let `f(p)` be the probability that `o` is connected to the complement of a finite set `Λ`. If
`φ_p(S) ≥ 1` for all `S ⊆ Λ` containing `o`, then `f'(p) ≥ (1 - f(p)) / (p (1 - p))`. This follows
from Russo's formula by conditioning on the set of vertices of `Λ` not connected to the complement.

* `one_sub_measureReal_escapes_le`: the inequality for the expected number of pivotal edges;
* `le_of_hasDerivAt_of_one_sub_le`: integration of the differential inequality;
* `le_measureReal_escapes`: the resulting lower bound, uniform in `Λ`.

Reference: H. Duminil-Copin and V. Tassion, *Comm. Math. Phys.* 343 (2016) 725–745.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The vertices of `Λ` which are not connected to the complement of `Λ`. -/
private def trapped (G : SimpleGraph V) (Λ S : Finset V) : Set (Set (Sym2 V)) :=
  {ω | {x | x ∈ Λ ∧ ¬ Escapes G ω Set.univ Λ x} = (S : Set V)}

omit [G.LocallyFinite] in
/-- A boundary edge of the trapped set which is joined to `o` is closed and pivotal. -/
private theorem pivotal_of_trapped {o a b : V} {Λ S : Finset V} {ω : Set (Sym2 V)}
    (hω : ω ∈ trapped G Λ S) (hoa : ConnectedIn G ω S o a) (hab : G.Adj a b) (hb : b ∉ S) :
    ω ∈ pivotal {ω | Escapes G ω Set.univ Λ o} s(a, b) ∩ {ω | s(a, b) ∉ ω} := by
  have h (x : V) : (x ∈ Λ ∧ ¬ Escapes G ω Set.univ Λ x) ↔ x ∈ S := Set.ext_iff.1 hω x
  have hbe : Escapes G ω Set.univ Λ b := by
    by_cases hbΛ : b ∈ Λ
    · by_contra hbe
      exact hb ((h b).1 ⟨hbΛ, hbe⟩)
    · exact ⟨b, hbΛ, .refl trivial⟩
  refine ⟨⟨?_, fun ho ↦ ((h o).2 hoa.left_mem).2 (ho.mono Set.sdiff_subset subset_rfl)⟩,
    fun he ↦ ((h a).2 hoa.right_mem).2 (hbe.head
      (.of_adj (openGraph_adj.2 ⟨hab, he⟩) trivial trivial))⟩
  have hsub := Set.subset_insert s(a, b) ω
  have hopen : ConnectedIn G (insert s(a, b) ω) Set.univ a b :=
    .of_adj (openGraph_adj.2 ⟨hab, Set.mem_insert _ _⟩) trivial trivial
  exact ((hbe.mono hsub subset_rfl).head hopen).head (hoa.mono hsub (Set.subset_univ _))

/-- If `φ_p(S) ≥ 1` for all `S ⊆ Λ` containing `o`, the expected number of pivotal edges for the
escape from `Λ` is at least `(1 - P_p[escape]) / (p (1 - p))`. -/
theorem one_sub_measureReal_escapes_le {o : V} {Λ : Finset V} (ho : o ∈ Λ) (p : I)
    (hφ : ∀ S ⊆ Λ, o ∈ S → 1 ≤ phi G o S p) :
    1 - setBer(G.edgeSet, p).real {ω | Escapes G ω Set.univ Λ o} ≤
      p * (1 - p) * ∑ e ∈ edgesMeeting G Λ,
        setBer(G.edgeSet, p).real (pivotal {ω | Escapes G ω Set.univ Λ o} e) := by
  classical
  set P := setBer(G.edgeSet, p)
  set A : Set (Set (Sym2 V)) := {ω | Escapes G ω Set.univ Λ o}
  set F := edgesMeeting G Λ
  have hA : DependsOn (coordEvent A) F := (dependsOn_escapes Λ Set.univ o).mono fun _ h ↦ h.1
  have hTm (S : Finset V) : MeasurableSet (trapped G Λ S) :=
    measurableSet_of_dependsOn (F := F)
      ((dependsOn_nonescaping_eq Λ (S : Set V)).mono fun _ h ↦ h.1)
  have hTd : Set.PairwiseDisjoint (Set.univ : Set (Finset V)) (trapped G Λ) := fun S _ S' _ hne ↦
    Set.disjoint_left.2 fun ω h h' ↦ hne (Finset.coe_injective (Eq.trans (Eq.symm h) h'))
  -- Closed pivotal edges.
  have hclosed (e : Sym2 V) (he : e ∈ F) :
      P.real (pivotal A e ∩ {ω | e ∉ ω}) = P.real (pivotal A e) * (1 - p) := by
    have hpiv : DependsOn (coordEvent (pivotal A e)) (F.erase e : Finset (Sym2 V)) := by
      convert dependsOn_pivotal hA e
    have hmem : MeasurableSet {ω : Set (Sym2 V) | e ∈ ω} := measurableSet_of_dependsOn (dependsOn_mem e)
    rw [measureReal_inter_of_dependsOn (B := {ω | e ∉ ω}) hpiv (dependsOn_notMem e) (by simp)]
    congr 1
    have := probReal_compl_eq_one_sub (μ := P) hmem
    rw [measureReal_mem_edge (edgesMeeting_subset Λ he)] at this
    exact this
  -- The contribution of a fixed trapped set.
  have hS (S : Finset V) (hSΛ : S ⊆ Λ) (hoS : o ∈ S) :
      P.real (trapped G Λ S) ≤
        p * ∑ e ∈ F, P.real (pivotal A e ∩ {ω | e ∉ ω} ∩ trapped G Λ S) := by
    let D : Finset (Σ _ : V, V) := S.sigma fun x ↦ (G.neighborFinset x).filter (· ∉ S)
    have hD {d : Σ _ : V, V} : d ∈ D ↔ d.1 ∈ S ∧ G.Adj d.1 d.2 ∧ d.2 ∉ S := by simp [D]
    have hind (x : V) : P.real {ω | ConnectedIn G ω S o x} * P.real (trapped G Λ S) =
        P.real ({ω | ConnectedIn G ω S o x} ∩ trapped G Λ S) := by
      let E₁ := (edgesMeeting G S).filter fun e ↦ ∀ z ∈ e, z ∈ S
      let E₂ := F.filter fun e ↦ ∃ z ∈ e, z ∉ S
      have h₁ : DependsOn (coordEvent {ω | ConnectedIn G ω S o x}) (E₁ : Set (Sym2 V)) :=
        (dependsOn_connectedIn S o x).mono fun e he ↦ by simpa [E₁] using he
      have h₂ : DependsOn (coordEvent (trapped G Λ S)) (E₂ : Set (Sym2 V)) :=
        (dependsOn_nonescaping_eq Λ (S : Set V)).mono fun e he ↦ by simpa [E₂, F] using he
      refine (measureReal_inter_of_dependsOn h₁ h₂ (Finset.disjoint_left.2 fun e he he' ↦ ?_) p).symm
      obtain ⟨z, hz, hzS⟩ := (Finset.mem_filter.1 he').2
      exact hzS ((Finset.mem_filter.1 he).2 z hz)
    have hinj : Set.InjOn (fun d : Σ _ : V, V ↦ s(d.1, d.2)) D := by
      rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
      have h := hD.1 h
      have h' := hD.1 h'
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h.1 h'.2.2
    calc P.real (trapped G Λ S)
        ≤ phi G o S p * P.real (trapped G Λ S) :=
          le_mul_of_one_le_left measureReal_nonneg (hφ S hSΛ hoS)
      _ = p * ∑ d ∈ D, P.real ({ω | ConnectedIn G ω S o d.1} ∩ trapped G Λ S) := by
          rw [phi, mul_assoc, Finset.sum_mul, Finset.sum_sigma]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr (by congr) fun y _ ↦ hind x
      _ ≤ p * ∑ d ∈ D, P.real (pivotal A s(d.1, d.2) ∩ {ω | s(d.1, d.2) ∉ ω} ∩ trapped G Λ S) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦ ?_) p.2.1
          have hd := hD.1 hd
          exact measureReal_mono fun ω hω ↦ ⟨pivotal_of_trapped hω.2 hω.1 hd.2.1 hd.2.2, hω.2⟩
      _ = p * ∑ e ∈ D.image fun d ↦ s(d.1, d.2),
            P.real (pivotal A e ∩ {ω | e ∉ ω} ∩ trapped G Λ S) := by
          rw [Finset.sum_image hinj]
      _ ≤ p * ∑ e ∈ F, P.real (pivotal A e ∩ {ω | e ∉ ω} ∩ trapped G Λ S) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun _ _ _ ↦ measureReal_nonneg) p.2.1
          intro e he
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
          have hd := hD.1 hd
          exact mem_edgesMeeting.2 ⟨hd.2.1, d.1, hSΛ hd.1, by simp⟩
  -- The complement of the escape event is covered by the possible trapped sets.
  have hcover : Aᶜ ⊆ ⋃ S ∈ Λ.powerset.filter (o ∈ ·), trapped G Λ S := by
    intro ω hω
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨Λ.filter fun x ↦ ¬ Escapes G ω Set.univ Λ x, ?_, by ext; simp⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      Finset.mem_filter.2 ⟨ho, hω⟩⟩
  calc 1 - P.real A = P.real Aᶜ := (probReal_compl_eq_one_sub (measurableSet_of_dependsOn hA)).symm
    _ ≤ ∑ S ∈ Λ.powerset with o ∈ S, P.real (trapped G Λ S) :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ S ∈ Λ.powerset with o ∈ S,
          p * ∑ e ∈ F, P.real (pivotal A e ∩ {ω | e ∉ ω} ∩ trapped G Λ S) :=
        Finset.sum_le_sum fun S hS' ↦ hS S (Finset.mem_powerset.1 (Finset.mem_filter.1 hS').1)
          (Finset.mem_filter.1 hS').2
    _ = p * ∑ e ∈ F, ∑ S ∈ Λ.powerset with o ∈ S,
          P.real (pivotal A e ∩ {ω | e ∉ ω} ∩ trapped G Λ S) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ p * ∑ e ∈ F, P.real (pivotal A e ∩ {ω | e ∉ ω}) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) p.2.1
        have hm : MeasurableSet (pivotal A e ∩ {ω | e ∉ ω}) :=
          (measurableSet_of_dependsOn (dependsOn_pivotal hA e)).inter
            (measurableSet_of_dependsOn (dependsOn_notMem e))
        rw [← measureReal_biUnion_finset (fun S _ S' _ hne ↦
          (hTd trivial trivial hne).mono Set.inter_subset_right Set.inter_subset_right)
          fun S _ ↦ hm.inter (hTm S)]
        exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
    _ = p * (1 - p) * ∑ e ∈ F, P.real (pivotal A e) := by
        rw [Finset.sum_congr rfl hclosed, ← Finset.sum_mul]
        ring

/-- Integration of `1 - f ≤ t (1 - t) f'` on `(a, 1)`. -/
theorem le_of_hasDerivAt_of_one_sub_le {f f' : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hfa : 0 ≤ f a)
    (h : ∀ t ∈ Set.Ioo a 1, 1 - f t ≤ t * (1 - t) * f' t) {p : ℝ} (hp : p ∈ Set.Ioc a 1) :
    (p - a) / (p * (1 - a)) ≤ f p := by
  have ha1 : 0 < 1 - a := by linarith [ha.2]
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf t).continuousAt
  have main : ∀ q ∈ Set.Ioo a 1, (q - a) / (q * (1 - a)) ≤ f q := by
    intro q hq
    have hq0 : 0 < q := ha.1.trans_lt hq.1
    have hq1 : 0 < 1 - q := by linarith [hq.2]
    have hder (t : ℝ) (ht : t < 1) : HasDerivAt (fun t ↦ (1 - f t) * (t / (1 - t)))
        (-f' t * (t / (1 - t)) + (1 - f t) * ((1 * (1 - t) - t * -1) / (1 - t) ^ 2)) t := by
      have h1 : 1 - t ≠ 0 := by linarith
      exact ((hf t).const_sub 1).mul ((hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_sub 1) h1)
    have hanti : AntitoneOn (fun t ↦ (1 - f t) * (t / (1 - t))) (Set.Icc a q) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a q)
        (fun t ht ↦ (hder t (ht.2.trans_lt hq.2)).continuousAt.continuousWithinAt)
        (fun t ht ↦ ?_) fun t ht ↦ ?_ <;> rw [interior_Icc] at ht
      · exact (hder t (ht.2.trans hq.2)).differentiableAt.differentiableWithinAt
      · have ht1 : 0 < 1 - t := by linarith [ht.2, hq.2]
        rw [(hder t (ht.2.trans hq.2)).deriv]
        have heq : -f' t * (t / (1 - t)) + (1 - f t) * ((1 * (1 - t) - t * -1) / (1 - t) ^ 2) =
            ((1 - f t) - t * (1 - t) * f' t) / (1 - t) ^ 2 := by
          field_simp
          ring
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (h t ⟨ht.1, ht.2.trans hq.2⟩)) (by positivity)
    have hle := hanti (Set.left_mem_Icc.2 hq.1.le) (Set.right_mem_Icc.2 hq.1.le) hq.1.le
    have hle' : (1 - f q) * (q / (1 - q)) ≤ a / (1 - a) :=
      hle.trans (mul_le_of_le_one_left (div_nonneg ha.1 ha1.le) (by linarith))
    rw [← mul_div_assoc, div_le_div_iff₀ hq1 ha1] at hle'
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rcases hp.2.lt_or_eq with hp1 | rfl
  · exact main p ⟨hp.1, hp1⟩
  · have hlim : Filter.Tendsto (fun q : ℝ ↦ (q - a) / (q * (1 - a))) (nhdsWithin 1 (Set.Iio 1))
        (nhds ((1 - a) / (1 * (1 - a)))) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using ha1.ne')
    refine le_of_tendsto_of_tendsto hlim
      ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hp.1] with q hq using main q hq

/-- **Mean-field lower bound.** If `φ_t(S) ≥ 1` for all `t ∈ (a, 1)` and all finite `S`
containing `o`, then the escape probabilities are at least `(p - a) / (p (1 - a))` for `p > a`. -/
theorem le_measureReal_escapes {o : V} {Λ : Finset V} (ho : o ∈ Λ) {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hφ : ∀ t : I, a < t → (t : ℝ) < 1 → ∀ S : Finset V, o ∈ S → 1 ≤ phi G o S t)
    {p : I} (hp : a < p) :
    (p - a) / (p * (1 - a)) ≤ setBer(G.edgeSet, p).real {ω | Escapes G ω Set.univ Λ o} := by
  classical
  set A : Set (Set (Sym2 V)) := {ω | Escapes G ω Set.univ Λ o}
  set F := edgesMeeting G Λ
  have hA : DependsOn (coordEvent A) F := (dependsOn_escapes Λ Set.univ o).mono fun _ h ↦ h.1
  have hF : (F : Set (Sym2 V)) ⊆ G.edgeSet := edgesMeeting_subset Λ
  rw [measureReal_eq_localPoly hA hF]
  refine le_of_hasDerivAt_of_one_sub_le ha (fun t ↦ hasDerivAt_localPoly isUpperSet_escapes t)
    (localPoly_nonneg _ _ ⟨ha.1, ha.2.le⟩) (fun t ht ↦ ?_) ⟨hp, p.2.2⟩
  let t' : I := ⟨t, ha.1.trans ht.1.le, ht.2.le⟩
  have key := one_sub_measureReal_escapes_le (G := G) ho t' fun S _ hoS ↦ hφ t' ht.1 ht.2 S hoS
  rw [measureReal_eq_localPoly hA hF] at key
  refine key.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ measureReal_pivotal_eq hA hF e t'

end TruthMines.Core.Probability.StatMech
