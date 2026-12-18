module

public import TruthMines.HardSquareMixing.Lattice

/-!
# Checkerboard order on finite hard-square volumes

Adding an even site increases every increasing expectation. To prove this,
condition on its occupation and remove all its neighbors, using the same
assertion for the opposite color on smaller graphs.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing

noncomputable section

variable {a : Site → ℝ} {f g : Observable} {K V W I : Region} {v w : Site} {b : Bool}

lemma mass_eq (ha : 0 ≤ a) (V : Region) (f : Observable) :
    mass a V f = partition a V * average a V f := by
  rw [average,mul_div_cancel₀ _ (partition_pos ha V).ne']

lemma average_add (a : Site → ℝ) (V : Region) (f g : Observable) :
    average a V (fun I => f I + g I) = average a V f + average a V g := by
  simp only [average, mass, mul_add, Finset.sum_add_distrib, add_div]

lemma average_neg (a : Site → ℝ) (V : Region) (f : Observable) :
    average a V (fun I => -f I) = -average a V f := by
  simp only [average, mass, mul_neg, Finset.sum_neg_distrib, neg_div]

lemma average_scale (a : Site → ℝ) (V : Region) (r : ℝ) (f : Observable) :
    average a V (fun I => r * f I) = r * average a V f := by
  simp only [average, mass, mul_left_comm _ r, ← Finset.mul_sum, mul_div_assoc]

lemma average_const (ha : 0 ≤ a) (V : Region) (c : ℝ) :
    average a V (fun _ => c) = c := by
  simp only [average, mass, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ c (partition_pos ha V).ne'

lemma average_le (ha : 0 ≤ a) (h : ∀ I ⊆ V, f I ≤ g I) : average a V f ≤ average a V g := by
  apply div_le_div_of_nonneg_right _ (partition_pos ha V).le
  exact Finset.sum_le_sum fun I hi => mul_le_mul_of_nonneg_left
    (h I (mem_configurations.mp hi).1) (Finset.prod_nonneg fun i _ => ha i)

lemma average_change (ha : 0 ≤ a) (hv : v ∈ V) (f : Observable) :
    partition a V * (average a V f - average a (V.erase v) f) =
    a v * partition a (V.erase v \ near v) *
      (average a (V.erase v \ near v) (fun I => f (insert v I)) - average a (V.erase v) f) := by
  rw [mul_sub, ← mass_eq ha, mass_delete hv, mass_eq ha (V.erase v),
    mass_eq ha (V.erase v \ near v), partition_delete hv]
  ring

def color (v : Site) : Bool := decide ((v.1+v.2) % 2 = 0)

lemma color_ne (h : w ∈ near v) : color w ≠ color v := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
  simp only [steps,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;>
    simp [color] <;> omega

/-- Adding a site of color b raises the observable, and adding one
of the other color lowers it. -/
def Rises (b : Bool) (f : Observable) : Prop :=
  ∀ (I : Region) (v : Site), v ∉ I →
    (color v = b → f I ≤ f (insert v I)) ∧ (color v ≠ b → f (insert v I) ≤ f I)

lemma Rises.flip (h : Rises b f) : Rises (!b) (fun I => -f I) := by
  intro I v hv
  obtain ⟨hu,hd⟩ := h I v hv
  constructor
  · intro hc
    exact neg_le_neg (hd (by simp [hc]))
  · intro hc
    exact neg_le_neg (hu (by simpa using hc))

lemma grow (F : Region → ℝ) (hs : V ⊆ W)
    (step : ∀ X, V ⊆ X → X ⊆ W → ∀ u ∈ X, u ∉ V → F (X.erase u) ≤ F X) :
    F V ≤ F W := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases h : W ⊆ V
    · rw [Finset.Subset.antisymm hs h]
    obtain ⟨u,hu,hu'⟩ := Finset.not_subset.mp h
    have e : V ⊆ W.erase u := Finset.subset_erase.mpr ⟨hs,hu'⟩
    exact (ih _ (Finset.erase_ssubset hu) e (fun X h₁ h₂ =>
      step X h₁ (h₂.trans (Finset.erase_subset _ _)))).trans
        (step W hs (Finset.Subset.refl _) u hu hu')

lemma Rises.erase (hf : Rises b f) (ha : 0 ≤ a) (hv : v ∈ V) (hc : color v = b) :
    average a (V.erase v) f ≤ average a V f := by
  induction V using Finset.strongInductionOn generalizing v b f with
  | _ V ih =>
    have hs : average a (V.erase v) f ≤ average a (V.erase v \ near v) f := by
      have hh := grow (fun W => average a W (fun I => -f I))
        (show V.erase v \ near v ⊆ V.erase v from Finset.sdiff_subset)
        (fun X _ hx u hu hun => by
          have hn : u ∈ near v := by
            by_contra e
            exact hun (Finset.mem_sdiff.mpr ⟨hx hu,e⟩)
          have hu' : color u = !b := by
            have := color_ne hn
            rw [hc] at this
            cases b <;> simpa using this
          exact ih X (Finset.ssubset_of_subset_of_ssubset hx (Finset.erase_ssubset hv))
            hf.flip hu hu')
      simpa only [average_neg,neg_le_neg_iff] using hh
    have ht : average a (V.erase v \ near v) f ≤
        average a (V.erase v \ near v) (fun I => f (insert v I)) := by
      apply average_le ha
      intro I h
      exact (hf I v (fun hm => (Finset.notMem_erase v V)
        (Finset.sdiff_subset (h hm)))).1 hc
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (partition_pos ha V)
    rw [average_change ha hv]
    exact mul_nonneg (mul_nonneg (ha v) (partition_pos ha _).le) (sub_nonneg.mpr (hs.trans ht))

/-- The observable only reads the occupied sites of K. -/
def Reads (K : Region) (f : Observable) : Prop := ∀ I, f I = f (I ∩ K)

lemma Reads.ignores (h : Reads K f) (hv : v ∉ K) (I : Region) :
    f (insert v I) = f I := by
  have e : insert v I ∩ K = I ∩ K := by ext; simp; grind
  exact (h _).trans ((congrArg f e).trans (h I).symm)

lemma Reads.isolated (h : Reads K f) (ha : 0 ≤ a)
    (hv : v ∈ V) (hk : v ∉ K) (hn : ∀ w ∈ V, w ∉ near v) :
    average a (V.erase v) f = average a V f := by
  have e : V.erase v \ near v = V.erase v :=
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr
      fun _ hw => hn _ (Finset.mem_of_mem_erase hw))
  have g := average_change ha hv f
  rw [e, show (fun I => f (insert v I)) = f from funext (h.ignores hk),
    sub_self, mul_zero] at g
  exact (sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (partition_pos ha V).ne')).symm

/-- Every vertex with a neighbor outside the region has color b. -/
def Rim (b : Bool) (V : Region) : Prop :=
  ∀ v ∈ V, color v ≠ b → near v ⊆ V

lemma exists_rim (b : Bool) (K : Region) : ∃ V, K ⊆ V ∧ Rim b V := by
  let V := K ∪ (K.biUnion near).filter (fun v => color v = b)
  refine ⟨V,Finset.subset_union_left,?_⟩
  intro v hv hc w hw
  have hk : v ∈ K := (Finset.mem_union.mp hv).resolve_right
    (fun h => hc (Finset.mem_filter.mp h).2)
  have he : color w = b := by
    have := color_ne hw
    cases b <;> simp_all
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨v,hk,hw⟩,he⟩)

lemma Rim.bounds (r : Rim b V) (ha : 0 ≤ a) (h : Reads K f) (hf : Rises b f)
    (hk : K ⊆ V) (hw : V ⊆ W) : average a W f ≤ average a V f := by
  let U := W.filter (fun v => v ∈ V ∨ color v = b)
  have hu : V ⊆ U := fun _ hv => Finset.mem_filter.mpr ⟨hw hv,Or.inl hv⟩
  have huu : U ⊆ W := Finset.filter_subset _ _
  have top := grow (fun X => average a X (fun I => -f I)) huu (fun X _ hx v hv hn => by
    have hc : color v ≠ b := fun he => hn (Finset.mem_filter.mpr ⟨hx hv,Or.inr he⟩)
    exact hf.flip.erase ha hv (by cases b <;> simp_all))
  have low := grow (fun X => -average a X f) hu (fun X _ hx v hv hn => by
    have hc : color v = b := (Finset.mem_filter.mp (hx hv)).2.resolve_left hn
    have iso : ∀ w ∈ X, w ∉ near v := by
      intro w hw' hn'
      have hne : color w ≠ b := hc ▸ color_ne hn'
      have hm := (Finset.mem_filter.mp (hx hw')).2.resolve_right hne
      exact hn (r _ hm hne (near_symm hn'))
    exact (congrArg Neg.neg (h.isolated ha hv (fun he => hn (hk he)) iso)).le)
  simp only [average_neg,neg_le_neg_iff] at top low
  exact top.trans low

end
end TruthMines.HardSquareMixing
