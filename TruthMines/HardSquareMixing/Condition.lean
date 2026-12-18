module

public import TruthMines.HardSquareMixing.Symmetry

/-!
# Conditioning a finite volume on a separating shell

The shell need only contain all exterior neighbors of the interior.
No relation between the shell and the distant boundary is assumed.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing

noncomputable section

def allowed (U J : Region) : Region := U \ J.biUnion near

variable {a : Site → ℝ} {U B V K J I : Region} {f : Observable} {v : Site} {b : Bool}

lemma mem_allowed : v ∈ allowed U J ↔ v ∈ U ∧ ∀ w ∈ J, v ∉ near w := by
  simp [allowed]

lemma assemble (hs : U ⊆ V) (hj : J ∈ configurations (V \ U))
    (hk : K ∈ configurations (allowed U J)) : K ∪ J ∈ configurations V := by
  obtain ⟨sj,ij⟩ := mem_configurations.mp hj
  obtain ⟨sk,ik⟩ := mem_configurations.mp hk
  refine mem_configurations.mpr ⟨Finset.union_subset
    ((sk.trans Finset.sdiff_subset).trans hs) (sj.trans Finset.sdiff_subset),?_⟩
  intro v hv w hw
  rcases Finset.mem_union.mp hv with hv|hv <;> rcases Finset.mem_union.mp hw with hw|hw
  · exact ik _ hv _ hw
  · exact fun h => (mem_allowed.mp (sk hv)).2 _ hw (near_symm h)
  · exact (mem_allowed.mp (sk hw)).2 _ hv
  · exact ij _ hv _ hw

lemma split_out (hi : I ∈ configurations V) (U : Region) :
    I \ U ∈ configurations (V \ U) := by
  obtain ⟨hs,h⟩ := mem_configurations.mp hi
  exact mem_configurations.mpr ⟨Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _),
    h.mono Finset.sdiff_subset⟩

lemma split_in (hi : I ∈ configurations V) (U : Region) :
    I ∩ U ∈ configurations (allowed U (I \ U)) := by
  obtain ⟨_,h⟩ := mem_configurations.mp hi
  refine mem_configurations.mpr ⟨?_,h.mono Finset.inter_subset_left⟩
  intro v hv
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hv
  exact mem_allowed.mpr ⟨h₂,fun _ hw => h _ (Finset.mem_sdiff.mp hw).1 _ h₁⟩

lemma split_join (I U : Region) : (I ∩ U) ∪ (I \ U) = I := by
  ext
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

lemma mass_split (a : Site → ℝ) (hs : U ⊆ V) (f : Observable) :
    mass a V f = ∑ J ∈ configurations (V \ U), (∏ v ∈ J, a v) *
      mass a (allowed U J) (fun K => f (K ∪ J)) := by
  simp only [mass,Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun I _ => ⟨I \ U,I ∩ U⟩)
    (fun p _ => p.2 ∪ p.1) (fun I hi => Finset.mem_sigma.mpr
      ⟨split_out hi _,split_in hi _⟩) ?_ ?_ ?_ ?_
  · rintro ⟨J,K⟩ h
    obtain ⟨hj,hk⟩ := Finset.mem_sigma.mp h
    exact assemble hs hj hk
  · intro I _
    exact split_join _ _
  · rintro ⟨J,K⟩ h
    obtain ⟨hj,hk⟩ := Finset.mem_sigma.mp h
    have sj : J ⊆ V \ U := (mem_configurations.mp hj).1
    have sk : K ⊆ U := (mem_configurations.mp hk).1.trans Finset.sdiff_subset
    have h₁ : (K ∪ J) \ U = J := by
      ext v
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hv => h.2 (sk hv)),
        fun hv => ⟨Or.inr hv,(Finset.mem_sdiff.mp (sj hv)).2⟩⟩
    have h₂ : (K ∪ J) ∩ U = K := by
      ext v
      simp only [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hv => (Finset.mem_sdiff.mp (sj hv)).2 h.2),
        fun hv => ⟨Or.inl hv,sk hv⟩⟩
    simp [h₁,h₂]
  · intro I _
    have h : Disjoint (I ∩ U) (I \ U) := Finset.disjoint_left.mpr fun _ hv hw =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hv).2
    have eq := Finset.prod_union h (f := a)
    rw [split_join] at eq
    dsimp only
    rw [split_join,eq]
    ring

structure Surrounds (U B : Region) : Prop where
  disjoint : Disjoint U B
  cover : ∀ v ∈ U, ∀ w ∈ near v, w ∉ U → w ∈ B

/-- Average with the specified shell configuration J. -/
def inside (a : Site → ℝ) (U : Region) (f : Observable) (J : Region) :=
  average a (allowed U J) (fun K => f (K ∪ J))

def onShell (a : Site → ℝ) (U B : Region) (f : Observable) (I : Region) :=
  inside a U f (I ∩ B)

lemma reads_shell (a : Site → ℝ) (U B : Region) (f : Observable) :
    Reads B (onShell a U B f) := by
  intro I
  simp [onShell,Finset.inter_assoc]

lemma Surrounds.reduce (h : Surrounds U B) (hd : Disjoint U J) :
    allowed U J = allowed U (J ∩ B) := by
  ext v
  rw [mem_allowed,mem_allowed]
  constructor
  · exact fun ⟨hv,he⟩ => ⟨hv,fun _ hw => he _ (Finset.mem_inter.mp hw).1⟩
  · rintro ⟨hv,he⟩
    refine ⟨hv,?_⟩
    intro w hw hn
    have hu : w ∉ U := fun hu => Finset.disjoint_left.mp hd hu hw
    exact he _ (Finset.mem_inter.mpr ⟨hw,h.cover _ hv _ (near_symm hn) hu⟩) hn

lemma Surrounds.conditional (h : Surrounds U B) (ha : 0 ≤ a)
    (hf : Reads (U ∪ B) f) (hs : U ⊆ V) :
    average a V f = average a V (onShell a U B f) := by
  rw [average,average,mass_split a hs,mass_split a hs]
  congr 1
  apply Finset.sum_congr rfl
  intro J hj
  congr 1
  have hd : Disjoint U J := Finset.disjoint_left.mpr fun _ hu hw =>
    (Finset.mem_sdiff.mp ((mem_configurations.mp hj).1 hw)).2 hu
  rw [mass_eq ha,mass_eq ha]
  congr 1
  have e₁ : ∀ K ⊆ allowed U J, f (K ∪ J) = f (K ∪ (J ∩ B)) := by
    intro K hk
    have sk : K ⊆ U := hk.trans Finset.sdiff_subset
    have e : (K ∪ J) ∩ (U ∪ B) = K ∪ (J ∩ B) := by
      ext v
      simp only [Finset.mem_inter,Finset.mem_union]
      have hdis : v ∈ U → v ∈ J → False := fun hv => Finset.disjoint_left.mp hd hv
      have hsub : v ∈ K → v ∈ U := @sk v
      tauto
    exact (hf _).trans (congrArg f e)
  have e₂ : ∀ K ⊆ allowed U J, onShell a U B f (K ∪ J) = inside a U f (J ∩ B) := by
    intro K hk
    have d : Disjoint K B := h.disjoint.mono_left (hk.trans Finset.sdiff_subset)
    have e : (K ∪ J) ∩ B = J ∩ B := by
      ext v
      simp only [Finset.mem_inter,Finset.mem_union]
      have hdis : v ∈ K → v ∈ B → False := fun hv => Finset.disjoint_left.mp d hv
      tauto
    rw [onShell,e]
  have congrAvg {F G : Observable} (he : ∀ K ⊆ allowed U J, F K = G K) :
      average a (allowed U J) F = average a (allowed U J) G :=
    le_antisymm (average_le ha fun _ hk => (he _ hk).le) (average_le ha fun _ hk => (he _ hk).ge)
  rw [congrAvg (G := fun K => f (K ∪ (J ∩ B))) e₁,
    congrAvg (G := fun _ => inside a U f (J ∩ B)) e₂,average_const ha,h.reduce hd]
  rfl

lemma Surrounds.phase_eq (h : Surrounds U B) (ha : 0 ≤ a)
    (hf : Reads (U ∪ B) f) (b : Bool) :
    phase a b f = phase a b (onShell a U B f) := by
  exact tendsto_nhds_unique ((hf.limit ha b).congr'
    (toward_iff.mpr ⟨U,fun _ hs _ => h.conditional ha hf hs⟩))
      ((reads_shell _ _ _ _).limit ha b)

end
end TruthMines.HardSquareMixing
