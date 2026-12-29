module
public import WCCResearch.ResidualReports

/-!
# Simultaneous local constancy of Baire tests

Off a common meagre set every test in the countable list is locally
constant in the relative topology. This permits locally constant finite
choices at every stage, with any prescribed valid value at one base point.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X : Type*} [TopologicalSpace X] {G H : Set X}

def LocalOn {W : Type*} (G : Set X) (f : X → W) :=
  ∀ x ∈ G, ∀ᶠ z in 𝓝[G] x, f z = f x

theorem LocalOn.mono {W : Type*} {f : X → W} (h : LocalOn G f) (hs : H ⊆ G) :
    LocalOn H f :=
  fun x hx => (h x (hs hx)).filter_mono (nhdsWithin_mono x hs)

def test (S : Set X) : X → Prop := fun x => x ∈ S

theorem local_test {S : Set X} (h : BaireMeasurableSet S) :
    ∃ G ∈ residual X, LocalOn G (test S) := by
  obtain ⟨V,hv,he⟩ := h.residualEq_isOpen
  let G := {x | (x ∈ S) = (x ∈ V) ∧ (x ∈ closure V) = (x ∈ V)}
  refine ⟨G,inter_mem he (closure_residualEq hv.isLocallyClosed),?_⟩
  intro x hx
  by_cases hV : x ∈ V
  · filter_upwards [eventually_mem_nhdsWithin,
      (show ∀ᶠ z in 𝓝[G] x, z ∈ V from mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hV))] with z hz hz'
    exact hz.1.trans ((propext (iff_of_true hz' hV)).trans hx.1.symm)
  · have hxc : x ∈ (closure V)ᶜ := fun h' => hV (hx.2 ▸ h')
    filter_upwards [eventually_mem_nhdsWithin,
      (show ∀ᶠ z in 𝓝[G] x, z ∈ (closure V)ᶜ from
        mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxc))] with z hz hz'
    have hn : z ∉ V := fun h' => hz' (subset_closure h')
    exact hz.1.trans ((propext (iff_of_false hn hV)).trans hx.1.symm)

theorem local_tests {I : Type*} [Countable I] {S : I → Set X}
    (h : ∀ i, BaireMeasurableSet (S i)) :
    ∃ G ∈ residual X, ∀ i, LocalOn G (test (S i)) := by
  choose V hv ht using fun i => local_test (h i)
  refine ⟨⋂ i, V i, by
    rw [show (⋂ i, V i) = {x | ∀ i, x ∈ V i} by ext; simp]
    exact eventually_countable_forall.mpr hv, fun i => (ht i).mono (iInter_subset _ i)⟩

theorem choose_local {F : X → ℕ → Prop} (hf : ∀ j, LocalOn G (fun x => F x j))
    (hex : ∀ x ∈ G, ∃ j, F x j) {x₀ : X} {j₀ : ℕ} (h₀ : F x₀ j₀) :
    ∃ g : X → ℕ, LocalOn G g ∧ (∀ x ∈ G, F x (g x)) ∧ g x₀ = j₀ := by
  classical
  let g : X → ℕ := fun x => if F x j₀ then j₀ else
    if h : ∃ j, F x j then Nat.find h else j₀
  have good (x : X) (hx : x ∈ G) : F x (g x) := by
    by_cases h : F x j₀
    · simpa only [g,ite_eq_left h] using h
    · simpa only [g,ite_eq_right h,dite_eq_left (hex x hx)] using Nat.find_spec (hex x hx)
  have le (x : X) (hx : x ∈ G) (hn : ¬F x j₀) (i : ℕ) (hi : F x i) : g x ≤ i := by
    simp only [g,ite_eq_right hn,dite_eq_left (hex x hx)]
    exact Nat.find_min' _ hi
  refine ⟨g,?_,good,by simp only [g,ite_eq_left h₀]⟩
  intro x hx
  by_cases h : F x j₀
  · filter_upwards [hf j₀ x hx] with z hz
    simp only [g,hz,ite_eq_left h]
  · have hs : ∀ᶠ z in 𝓝[G] x, ∀ i ∈ Iic (g x), F z i = F x i :=
      (eventually_all_finite (finite_Iic _)).mpr fun i _ => hf i x hx
    filter_upwards [eventually_mem_nhdsWithin,hf j₀ x hx,hs] with z hz hz0 hzs
    have hz' : g z ≤ g x :=
      le z hz (hz0.symm ▸ h) _ ((hzs (g x) (mem_Iic.mpr le_rfl)).symm ▸ good x hx)
    exact le_antisymm hz' (le x hx h _ ((hzs (g z) (mem_Iic.mpr hz')) ▸ good z hz))

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
