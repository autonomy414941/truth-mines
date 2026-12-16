module

public import TruthMines.HardSquareMixing.Tangent

/-!
# Hard-core marginals on finite induced subgraphs of the square lattice

Each occupied site contributes its own activity. Deleting a site
conditions it to be vacant, and deleting the neighbors of an occupied
site implements its exclusion constraint.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing

noncomputable section

open Real Set


abbrev Site := ℤ × ℤ
abbrev Region := Finset Site

def steps : Region := {(1,0), (-1,0), (0,1), (0,-1)}

def near (v : Site) : Region := steps.image (v + ·)

def Independent (I : Region) : Prop := ∀ v ∈ I, ∀ w ∈ I, w ∉ near v

open scoped Classical in
def configurations (V : Region) := V.powerset.filter Independent

def partition (a : Site → ℝ) (V : Region) : ℝ := ∑ I ∈ configurations V, ∏ v ∈ I, a v

/-- Minus the logarithm of the vacancy probability. -/
def message (a : Site → ℝ) (V : Region) (v : Site) :=
  log (partition a V / partition a (V.erase v))

def marginal (a : Site → ℝ) (V : Region) (v : Site) :=
  1 - partition a (V.erase v) / partition a V

variable {a : Site → ℝ} {A : ℝ} {I V W : Region} {v w : Site}

lemma near_symm (h : w ∈ near v) : v ∈ near w := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨-d, ?_, by simp⟩
  simp [steps] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

lemma not_near_self (v : Site) : v ∉ near v := by
  intro h
  obtain ⟨d,hd,e⟩ := Finset.mem_image.mp h
  have : d = 0 := add_left_cancel (e.trans (add_zero v).symm)
  subst d
  exact (by decide : (0 : Site) ∉ steps) hd

lemma mem_configurations : I ∈ configurations V ↔ I ⊆ V ∧ Independent I := by
  simp [configurations]

lemma Independent.mono (h : Independent V) (hs : I ⊆ V) : Independent I :=
  fun i hi j hj => h i (hs hi) j (hs hj)

lemma partition_pos (ha : 0 ≤ a) (V : Region) : 0 < partition a V := by
  apply Finset.sum_pos' (fun _ _ => Finset.prod_nonneg (fun v _ => ha v))
  exact ⟨∅, mem_configurations.mpr ⟨Finset.empty_subset _, by simp [Independent]⟩, by simp⟩

lemma partition_mono (ha : 0 ≤ a) (hs : V ⊆ W) : partition a V ≤ partition a W := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Finset.prod_nonneg (fun v _ => ha v))
  intro I hi
  obtain ⟨e,g⟩ := mem_configurations.mp hi
  exact mem_configurations.mpr ⟨e.trans hs, g⟩

lemma with_site (hv : v ∈ V) :
    insert v I ∈ configurations V ↔ I.erase v ∈ configurations (V.erase v \ near v) := by
  rw [mem_configurations, mem_configurations]
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨?_, h.mono ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))⟩
    intro w hw
    obtain ⟨hne,hw'⟩ := Finset.mem_erase.mp hw
    have hg : w ∈ insert v I := Finset.mem_insert_of_mem hw'
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne,hs hg⟩,
      h v (Finset.mem_insert_self _ _) w hg⟩
  · rintro ⟨hs,h⟩
    rw [← (show insert v (I.erase v) = insert v I from Finset.insert_erase_eq_insert)]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hv, hs.trans
      ((Finset.sdiff_subset).trans (Finset.erase_subset _ _))⟩, ?_⟩
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
    · exact not_near_self _
    · exact (Finset.mem_sdiff.mp (hs hy)).2
    · exact fun he => (Finset.mem_sdiff.mp (hs hx)).2 (near_symm he)
    exact h _ hx _ hy

abbrev Observable := Region → ℝ

def mass (a : Site → ℝ) (V : Region) (f : Observable) : ℝ :=
  ∑ I ∈ configurations V, (∏ v ∈ I, a v) * f I

def average (a : Site → ℝ) (V : Region) (f : Observable) : ℝ :=
  mass a V f / partition a V

lemma mass_delete (hv : v ∈ V) (a : Site → ℝ) (f : Observable) :
    mass a V f = mass a (V.erase v) f +
      a v * mass a (V.erase v \ near v) (fun I => f (insert v I)) := by
  let F := configurations (V.erase v \ near v)
  have miss (J : Region) (hJ : J ∈ F) : v ∉ J := fun h =>
    (Finset.notMem_erase v V) (Finset.mem_sdiff.mp ((mem_configurations.mp hJ).1 h)).1
  have e : configurations V = configurations (V.erase v) ∪ F.image (insert v) := by
    ext J
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hj
      by_cases h : v ∈ J
      · right
        refine ⟨J.erase v, (with_site hv).mp ?_, Finset.insert_erase h⟩
        rwa [Finset.insert_eq_of_mem h]
      left
      obtain ⟨c,g⟩ := mem_configurations.mp hj
      exact mem_configurations.mpr ⟨fun i hi => Finset.mem_erase.mpr
        ⟨fun hi' => h (hi' ▸ hi), c hi⟩, g⟩
    · rintro (hj|⟨K,hK,rfl⟩)
      · obtain ⟨c,g⟩ := mem_configurations.mp hj
        exact mem_configurations.mpr ⟨c.trans (Finset.erase_subset _ _), g⟩
      rw [with_site hv, Finset.erase_eq_of_notMem (miss K hK)]
      exact hK
  have dis : Disjoint (configurations (V.erase v)) (F.image (insert v)) := by
    rw [Finset.disjoint_left]
    intro J hj hg
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hg
    exact (Finset.notMem_erase v V) ((mem_configurations.mp hj).1 (Finset.mem_insert_self _ _))
  have inj : InjOn (insert v) (F : Set Region) := by
    intro J hJ K hK e
    simpa [Finset.erase_insert (miss J hJ), Finset.erase_insert (miss K hK)]
      using congrArg (fun s : Region => s.erase v) e
  unfold mass
  rw [e, Finset.sum_union dis, Finset.sum_image inj, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun J hJ => by
    rw [Finset.prod_insert (miss J hJ),mul_assoc]

lemma partition_delete (hv : v ∈ V) (a : Site → ℝ) :
    partition a V = partition a (V.erase v) + a v * partition a (V.erase v \ near v) := by
  simpa only [mass, mul_one, partition] using mass_delete hv a (fun _ => 1)

lemma message_mem (ha : 0 ≤ a) (ha' : ∀ i, a i ≤ A) (V : Region) (v : Site) :
    message a V v ∈ Icc 0 (log (1+A)) := by
  have h := partition_pos ha (V.erase v)
  have e := partition_mono ha (Finset.erase_subset v V)
  have h₁ := (one_le_div h).mpr e
  refine ⟨log_nonneg h₁, log_le_log (by linarith) ((div_le_iff₀ h).mpr ?_)⟩
  by_cases hv : v ∈ V
  · rw [partition_delete hv]
    have w := partition_mono ha (show V.erase v \ near v ⊆ V.erase v from Finset.sdiff_subset)
    linarith only [mul_le_mul (ha' v) w (partition_pos ha _).le ((ha v).trans (ha' v))]
  rw [Finset.erase_eq_of_notMem hv] at *
  linarith [mul_nonneg ((ha v).trans (ha' v)) h.le]

lemma marginal_eq (ha : 0 ≤ a) (V : Region) (v : Site) :
    marginal a V v = 1 - exp (-message a V v) := by
  unfold message marginal
  rw [exp_neg, exp_log (div_pos (partition_pos ha _) (partition_pos ha _)), inv_div]

end

end TruthMines.HardSquareMixing
