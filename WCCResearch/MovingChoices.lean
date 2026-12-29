module
public import WCCResearch.LocalTests

/-!
# Nested continuous choices on the residual domain of a witness relation

At each step the current parameter patch is locally constant as a function
of the datum. Every finite prefix is preserved on some relative neighborhood.
A prescribed witness at a given point can stay in all its selected patches.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {b : ℕ → Set Y} {U : ℕ → Set (X × Y)}
    {H : Set X} {x₀ : X} {y₀ : Y}

def requests (U : ℕ → Set (X × Y)) (b : ℕ → Set Y) (H : Set X) :=
  (∀ j, LocalOn H (test (proj (⋂ n, U n) (b j)))) ∧
  (∀ n j, LocalOn H (test (fits (U n) (b j))))

theorem hit_gdelta (hu : ∀ n, IsOpen (U n)) (V : Set Y) (hv : IsOpen V) :
    IsGδ ((⋂ n, U n) ∩ Prod.snd ⁻¹' V) :=
  (IsGδ.iInter (fun n => (hu n).isGδ)).inter (hv.preimage continuous_snd).isGδ

theorem good_requests [CompleteSpace Y] [SecondCountableTopology Y]
    (hu : ∀ n, IsOpen (U n)) (hb : IsTopologicalBasis (range b)) :
    ∃ G ∈ residual X, requests U b G := by
  have hm (j : ℕ) : BaireMeasurableSet (proj (⋂ n, U n) (b j)) := by
    have e : proj (⋂ n, U n) (b j) =
        {x : X | ∃ y, (x,y) ∈ ((⋂ n, U n) ∩ Prod.snd ⁻¹' b j)} := by
      ext x
      simp only [proj,mem_ofPred_eq,mem_inter_iff,mem_preimage,and_comm]
    rw [e]
    exact projection_metric (hit_gdelta hu _ (hb.isOpen (mem_range_self j)))
  obtain ⟨G,hG,ht⟩ := local_tests hm
  have hf (i : ℕ × ℕ) : BaireMeasurableSet (fits (U i.1) (b i.2)) :=
    isOpen_interior.baireMeasurableSet
  obtain ⟨L,hL,hl⟩ := local_tests (S := fun i : ℕ × ℕ => fits (U i.1) (b i.2)) hf
  exact ⟨G ∩ L,inter_mem hG hL,fun j => (ht j).mono inter_subset_left,
    fun n j => (hl (n,j)).mono inter_subset_right⟩

theorem requests.mono {G : Set X} (h : requests U b G) (hs : H ⊆ G) :
    requests U b H :=
  ⟨fun j => (h.1 j).mono hs, fun n j => (h.2 n j).mono hs⟩

structure Live (U : ℕ → Set (X × Y)) (H : Set X) (x₀ : X) (y₀ : Y)
    (V : X → Set Y) : Prop where
  nearby : LocalOn H V
  opened : ∀ x ∈ H, IsOpen (V x)
  hit : ∀ x ∈ H, x ∈ proj (⋂ n, U n) (V x)
  through : y₀ ∈ V x₀

theorem Live.next (hu : ∀ n, IsOpen (U n)) (hb : IsTopologicalBasis (range b))
    (hq : requests U b H) (hx : x₀ ∈ H) (hy : ∀ n, (x₀,y₀) ∈ U n)
    {V : X → Set Y} (h : Live U H x₀ y₀ V) (n : ℕ) :
    ∃ W : X → Set Y, Live U H x₀ y₀ W ∧
      ∀ x ∈ H, Refine n (V x) (W x) ∧ x ∈ fits (U n) (W x) := by
  let F (x : X) (j : ℕ) := Refine n (V x) (b j) ∧
    x ∈ fits (U n) (b j) ∧ x ∈ proj (⋂ k, U k) (b j)
  have hf (j : ℕ) : LocalOn H (fun x => F x j) := by
    intro x hx'
    filter_upwards [h.nearby x hx',hq.2 n j x hx',hq.1 j x hx'] with z hv hf' hp
    unfold test at hf' hp
    unfold F
    rw [hv,hf',hp]
  have hex (x : X) (hx' : x ∈ H) : ∃ j, F x j := by
    obtain ⟨y,hV,hA⟩ := h.hit x hx'
    obtain ⟨j,hj,hyj,ht⟩ := refine_at hb (hu n) (h.opened x hx') hV
      (mem_iInter.mp hA n) n
    exact ⟨j,hj,ht,y,hyj,hA⟩
  obtain ⟨j,hj,hyj,ht⟩ := refine_at hb (hu n) (h.opened x₀ hx) h.through (hy n) n
  have h₀ : F x₀ j := ⟨hj,ht,y₀,hyj,mem_iInter.mpr hy⟩
  obtain ⟨g,hg,hf',hgj⟩ := choose_local hf hex h₀
  refine ⟨fun x => b (g x), ⟨?_,fun x _ => hb.isOpen (mem_range_self _),
    fun x hx' => (hf' x hx').2.2,by rw [hgj]; exact hyj⟩,
    fun x hx' => ⟨(hf' x hx').1,(hf' x hx').2.1⟩⟩
  intro x hx'
  filter_upwards [hg x hx'] with z hz
  exact congrArg b hz

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
