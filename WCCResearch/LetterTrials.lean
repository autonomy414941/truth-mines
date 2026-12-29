module
public import WCCResearch.TrialGame

/-!
# Finite labels for the replies

A label j carries both a witness patch and an open test on the data.
There can be many labels on the same patch. No quantified search over
a closed ball is needed at run time. When the test is a basic cylinder
in the data, a single cylinder test at the marked datum suffices.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {M Y : Type*} [TopologicalSpace M] [MetricSpace Y]
    {d : ℕ → Set M} {b : ℕ → Set Y} {U : ℕ → Set (M × Y)}
    {T : ℕ → ℕ → Set M} {m : ℕ → M}

structure Labels (U : ℕ → Set (M × Y)) (b : ℕ → Set Y) (T : ℕ → ℕ → Set M) : Prop where
  cover : ∀ y : Y, ∃ i, y ∈ b i
  opened : ∀ n j, IsOpen (T n j)
  sound : ∀ n j, ∀ x ∈ T n j, ∀ y ∈ closure (b j), (x,y) ∈ U n
  shrink : ∀ n i, ∀ x y, y ∈ b i → (x,y) ∈ U n →
    ∃ j, Refine n (b i) (b j) ∧ x ∈ T n j ∧ y ∈ b j

def letterTable (m : ℕ → M) (T : ℕ → ℕ → Set M) : Table :=
  fun n w j => m w ∈ T n j

theorem Labels.mem_fits (h : Labels U b T) (n j : ℕ) : T n j ⊆ fits (U n) (b j) :=
  interior_maximal (h.sound n j) (h.opened n j)

theorem Labels.residual_of_play [CompleteSpace Y] (h : Labels U b T)
    (hd : IsTopologicalBasis (range d)) (hm : marked d m)
    (hp : ¬Blocked d b (letterTable m T)) : meetsAll U ∈ residual M :=
  meetsAll_of_patches (patches_of_not_blocked hd
    (fun n w j hw hc => ⟨m w,hm w hw,h.mem_fits n j hc⟩) hp)

section Converse

variable {X : Type*} [MetricSpace X] {d' : ℕ → Set X} {m' : ℕ → X} {U' : ℕ → Set (X × Y)}
    {T' : ℕ → ℕ → Set X}

def territory (U : ℕ → Set (X × Y)) (b : ℕ → Set Y) (i : ℕ) :=
  interior (largeAt (proj (⋂ n, U n) (b i)))

omit [MetricSpace Y] in
theorem territory_holds (U : ℕ → Set (X × Y)) (b : ℕ → Set Y) :
    ∀ᶠ x in residual X, ∀ i, x ∈ proj (⋂ n, U n) (b i) → x ∈ territory U b i := by
  apply eventually_countable_forall.mpr
  intro i
  filter_upwards [residual_largeAt (proj (⋂ n, U n) (b i)),
    residual_interior (largeAt_closed (proj (⋂ n, U n) (b i)))] with x hx hx'
  exact fun h => hx' (hx h)

theorem Labels.leads (h : Labels U' b T') (n i : ℕ) :
    ∀ᶠ x in residual X, x ∈ territory U' b i →
      x ∈ ⋃ j ∈ {j | Refine n (b i) (b j)}, T' n j ∩ territory U' b j := by
  let V := ⋃ j ∈ {j | Refine n (b i) (b j)}, T' n j ∩ territory U' b j
  have hv : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ =>
    (h.opened n j).inter isOpen_interior
  have hr : ∀ᶠ x in residual X, x ∈ proj (⋂ n, U' n) (b i) → x ∈ V := by
    filter_upwards [territory_holds U' b] with x hx
    rintro ⟨y,hy,ha⟩
    obtain ⟨j,hr,ht,hj⟩ := h.shrink n i x y hy (mem_iInter.mp ha n)
    exact mem_iUnion₂.mpr ⟨j,hr,ht,hx j ⟨y,hj,ha⟩⟩
  filter_upwards [largeAt_le hv hr] with x hx
  exact fun ho => hx (interior_subset ho)

variable [BaireSpace X]

theorem Labels.cannot_lose (h : Labels U' b T') (hd : IsTopologicalBasis (range d'))
    (hm : marked d' m') {k i : ℕ} (hl : Loses d' b (letterTable m' T') k i) :
    ¬d' k ⊆ territory U' b i := by
  induction hl with
  | step k i v n hv _ ih =>
    intro hs
    have hv' := hd.isOpen (mem_range_self v)
    obtain ⟨x,hx,hx'⟩ := (dense_of_mem_residual (h.leads n i)).inter_open_nonempty _
      hv' hv.1
    obtain ⟨j,hij,ht,ho⟩ := mem_iUnion₂.mp (hx' (hs (hv.2 hx)))
    obtain ⟨w,hw,hw'⟩ := basic_inside hd
      (hv'.inter ((h.opened n j).inter isOpen_interior)) ⟨x,hx,ht,ho⟩
    exact ih w j ⟨⟨hw,hw'.trans inter_subset_left⟩,hij,(hw' (hm w hw)).2.1⟩
      (fun _ ha => (hw' ha).2.2)

theorem Labels.play_of_residual (h : Labels U' b T') (hd : IsTopologicalBasis (range d'))
    (hm : marked d' m') (hr : meetsAll U' ∈ residual X) :
    ¬Blocked d' b (letterTable m' T') := by
  rintro ⟨v,hv,hv'⟩
  have ho := hd.isOpen (mem_range_self v)
  obtain ⟨x,hx,⟨y,hy⟩,ha⟩ := (dense_of_mem_residual
    (inter_mem hr (territory_holds U' b))).inter_open_nonempty _ ho hv
  obtain ⟨i,hi⟩ := h.cover y
  have hs := ha i ⟨y,hi,mem_iInter.mpr hy⟩
  obtain ⟨k,hk,hk'⟩ := basic_inside hd (ho.inter isOpen_interior) ⟨x,hx,hs⟩
  exact h.cannot_lose hd hm (hv' k i ⟨hk,hk'.trans inter_subset_left⟩)
    (hk'.trans inter_subset_right)

end Converse

theorem Labels.play_iff_residual [MetrizableSpace M] [BaireSpace M] [CompleteSpace Y]
    (h : Labels U b T) (hd : IsTopologicalBasis (range d)) (hm : marked d m) :
    ¬Blocked d b (letterTable m T) ↔ meetsAll U ∈ residual M := by
  let _ := metrizableSpaceMetric M
  exact ⟨h.residual_of_play hd hm,h.play_of_residual hd hm⟩

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
