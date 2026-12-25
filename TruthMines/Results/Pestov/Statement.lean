module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Order

/-!
# Statements for a Counterexample to Pestov's Conjecture

Declares the binary canopy tree automorphism group `Tree`, right flows `Action`,
the enveloping ambit `Action.Envelope`, the child-ordering flow `ordering`,
`Claim.canonical_iso`, and `Claim.pestov_counterexample`.
-/

@[expose] public noncomputable section

open scoped Classical Pointwise
open Finset Set Filter Topology

namespace TruthMines.Results.Pestov

universe u v w

abbrev Vertex := ℕ × ℕ

def treeGroup : Subgroup (ℕ → Equiv.Perm ℕ) where
  carrier := {g | ∀ n k, g n k / 2 = g (n + 1) (k / 2)}
  one_mem' := by intro n k; rfl
  mul_mem' := by
    intro g h hg hh n k
    change g n (h n k) / 2 = g (n + 1) (h (n + 1) (k / 2))
    rw [hg, hh]
  inv_mem' := by
    intro g hg n k
    change (g n).symm k / 2 = (g (n + 1)).symm (k / 2)
    apply (g (n + 1)).injective
    rw [← hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

abbrev Tree := ↥treeGroup

def coord (g : Tree) (v : Vertex) : ℕ := g.val v.1 v.2

instance : TopologicalSpace Tree := TopologicalSpace.induced coord inferInstance

instance : T2Space Tree :=
  IsEmbedding.t2Space (f := coord) ⟨⟨rfl⟩, fun g h he => by
    apply Subtype.ext
    funext n
    apply Equiv.ext
    intro k
    exact congrFun he (n, k)⟩

instance : IsTopologicalGroup Tree where
  continuous_mul := by
    have hcont : ∀ v : Vertex, Continuous fun g : Tree => coord g v :=
      fun v => (continuous_apply v).comp (continuous_induced_dom (f := coord))
    apply continuous_induced_rng.mpr
    apply continuous_pi
    rintro ⟨n, k⟩
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc : Continuous fun q : Tree × Tree => coord q.2 (n, k) :=
      (hcont (n, k)).comp continuous_snd
    apply ((hcont (n, coord p.2 (n, k))).comp
      (continuous_fst (Y := Tree))).continuousAt.congr_of_eventuallyEq
    have hloc : ∀ᶠ q in 𝓝 p, coord q.2 (n, k) = coord p.2 (n, k) := by
      simpa only [ContinuousAt, nhds_discrete, tendsto_pure] using hc.continuousAt (x := p)
    filter_upwards [hloc] with q hq
    change coord q.1 (n, coord q.2 (n, k)) = coord q.1 (n, coord p.2 (n, k))
    rw [hq]
  continuous_inv := by
    have hcont : ∀ v : Vertex, Continuous fun g : Tree => coord g v :=
      fun v => (continuous_apply v).comp (continuous_induced_dom (f := coord))
    apply continuous_induced_rng.mpr
    apply continuous_pi
    rintro ⟨n, k⟩
    apply continuous_iff_continuousAt.mpr
    intro g
    apply (continuousAt_const (y := coord g⁻¹ (n, k))).congr_of_eventuallyEq
    have hloc : ∀ᶠ h in 𝓝 g, coord h (n, coord g⁻¹ (n, k)) = coord g (n, coord g⁻¹ (n, k)) := by
      simpa only [ContinuousAt, nhds_discrete, tendsto_pure] using
        (hcont (n, coord g⁻¹ (n, k))).continuousAt (x := g)
    filter_upwards [hloc] with h hh
    apply (h.val n).injective
    change coord h (n, coord h⁻¹ (n, k)) = coord h (n, coord g⁻¹ (n, k))
    have h1 : coord (h * h⁻¹) (n, k) = coord (g * g⁻¹) (n, k) := by
      rw [mul_inv_cancel, mul_inv_cancel]
    exact hh.symm ▸ h1

structure Action (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] where
  act : X → G → X
  unit : ∀ x, act x 1 = x
  mul : ∀ x g h, act x (g * h) = act (act x g) h
  cont : Continuous (fun p : X × G => act p.1 p.2)

namespace Action

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

def Hom (a : Action G X) (b : Action G Y) (f : X → Y) : Prop :=
  Continuous f ∧ ∀ x g, f (a.act x g) = b.act (f x) g

def IsMinimal (a : Action G X) : Prop :=
  Nonempty X ∧ ∀ x : X, DenseRange (a.act x)

/-- A distinguished point has dense orbit and maps to the
distinguished point of every compact Hausdorff ambit. -/
def Greatest (a : Action G X) (s : X) : Prop :=
  DenseRange (a.act s) ∧
  ∀ {Z : Type v} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (b : Action G Z) (z : Z), DenseRange (b.act z) →
      ∃ f : X → Z, a.Hom b f ∧ Function.Surjective f ∧ f s = z

def UniversalMinimal (a : Action G X) : Prop :=
  a.IsMinimal ∧
  ∀ {Z : Type v} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (b : Action G Z), b.IsMinimal →
      ∃ f : X → Z, a.Hom b f ∧ Function.Surjective f

variable (a : Action G X)

/-- Right translation by `g`. -/
def shift (g : G) : X → X := fun x => a.act x g

abbrev Envelope := ↥(closure (Set.range a.shift))

def embed (g : G) : a.Envelope := ⟨a.shift g, subset_closure (Set.mem_range_self g)⟩

def envelopeAction : Action G a.Envelope where
  act q g := ⟨fun x => a.act (q.val x) g, by
    let f : (X → X) → X → X := fun u x => a.act (u x) g
    have hc : Continuous f :=
      continuous_pi fun x =>
        (a.cont.comp (continuous_id.prodMk continuous_const)).comp (continuous_apply x)
    have he : f '' Set.range a.shift ⊆ Set.range a.shift := by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨h * g, funext (fun x => a.mul x h g)⟩
    exact closure_mono he (image_closure_subset_closure_image hc ⟨q.val, q.property, rfl⟩)⟩
  unit q := Subtype.ext (funext fun x => a.unit (q.val x))
  mul q g h := Subtype.ext (funext fun x => a.mul (q.val x) g h)
  cont := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    have h₁ : Continuous fun p : a.Envelope × G => p.1.val :=
      continuous_subtype_val.comp continuous_fst
    exact a.cont.comp (((continuous_apply x).comp h₁).prodMk continuous_snd)

end Action

abbrev Orders := Vertex → Bool

def label (x : Orders) (n k : ℕ) : Bool :=
  if k % 2 = 0 then x (n, k / 2) else !x (n, k / 2)

def pull (x : Orders) (g : Tree) : Orders :=
  fun v => label x v.1 (coord g (v.1, 2 * v.2))

def ordering : Action Tree Orders where
  act := pull
  unit x := by
    funext v
    simp [pull, label, coord]
  mul x g h := by
    have hparent : ∀ (g : Tree) (n k : ℕ), coord g (n, k) / 2 = coord g (n + 1, k / 2) :=
      fun g n k => g.property n k
    have hlabel_eq : ∀ (x : Orders) (g : Tree) (n k : ℕ),
        label (pull x g) n k = label x n (coord g (n, k)) := by
      intro x g n k
      obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
      · simp [pull, label]
      · have hne : label x n (coord g (n, 2 * j + 1)) ≠ label x n (coord g (n, 2 * j)) := by
          intro he
          have hp : coord g (n, 2 * j + 1) / 2 = coord g (n, 2 * j) / 2 := by
            rw [hparent, hparent, show (2 * j + 1) / 2 = (2 * j) / 2 by omega]
          have hmod : coord g (n, 2 * j + 1) % 2 = coord g (n, 2 * j) % 2 := by
            unfold label at he
            rw [hp] at he
            split_ifs at he with h1 h2 h2
            · omega
            · cases x (n, coord g (n, 2 * j) / 2) <;> simp at he
            · cases x (n, coord g (n, 2 * j) / 2) <;> simp at he
            · omega
          have hce : coord g (n, 2 * j + 1) = coord g (n, 2 * j) := by omega
          exact (by omega : 2 * j + 1 ≠ 2 * j) ((g.val n).injective hce)
        have hright : label (pull x g) n (2 * j + 1) = !pull x g (n, j) := by
          rw [label, ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
        rw [hright]
        change (!label x n (coord g (n, 2 * j))) = label x n (coord g (n, 2 * j + 1))
        revert hne
        cases label x n (coord g (n, 2 * j + 1)) <;> cases label x n (coord g (n, 2 * j)) <;> decide
    funext v
    exact (hlabel_eq x g v.1 (coord h (v.1, 2 * v.2))).symm
  cont := by
    have hcont : ∀ v : Vertex, Continuous fun g : Tree => coord g v :=
      fun v => (continuous_apply v).comp (continuous_induced_dom (f := coord))
    have hlabel_cont : ∀ n k : ℕ, Continuous fun x : Orders => label x n k := by
      intro n k
      unfold label
      by_cases h : k % 2 = 0
      · simpa only [h, ↓reduceIte] using continuous_apply (A := fun _ : Vertex => Bool) (n, k / 2)
      · simp only [h, ↓reduceIte]
        exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply _)
    apply continuous_pi
    rintro ⟨n, k⟩
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc : Continuous fun q : Orders × Tree => coord q.2 (n, 2 * k) :=
      (hcont (n, 2 * k)).comp continuous_snd
    apply ((hlabel_cont n (coord p.2 (n, 2 * k))).comp
      (continuous_fst (Y := Tree))).continuousAt.congr_of_eventuallyEq
    have hloc : ∀ᶠ q in 𝓝 p, coord q.2 (n, 2 * k) = coord p.2 (n, 2 * k) := by
      simpa only [ContinuousAt, nhds_discrete, tendsto_pure] using hc.continuousAt (x := p)
    filter_upwards [hloc] with q hq
    change label q.1 n (coord q.2 (n, 2 * k)) = label q.1 n (coord p.2 (n, 2 * k))
    rw [hq]

/-- Precompactness expressed by finite coverings by left translates
of identity neighborhoods. -/
def Precompact (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, (F : Set G) * U = Set.univ

def Canonical {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Action Tree X) (s : X) (b : Action Tree Y) (F : X → b.Envelope) : Prop :=
  a.Hom b.envelopeAction F ∧ F s = b.embed 1

/-- For any choice of greatest ambit and universal minimal flow of `Tree`,
the canonical pointed map is a homeomorphism and is unique. -/
def Claim.canonical_iso.{a, b} : Prop :=
  ∀ {X : Type a} {Y : Type b} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {act₁ : Action Tree X} {s : X}, Action.Greatest.{b} act₁ s →
    ∀ {act₂ : Action Tree Y}, Action.UniversalMinimal.{0} act₂ →
      ∃ e : X ≃ₜ act₂.Envelope, Canonical act₁ s act₂ e ∧
        ∀ F : X → act₂.Envelope, Canonical act₁ s act₂ F → F = e

/-- The nonprecompact group `Tree`, its greatest ambit `ordering.Envelope`,
a universal minimal flow, and the unique canonical morphism, which is a
homeomorphism. -/
def Claim.pestov_counterexample.{a} : Prop :=
  IsTopologicalGroup Tree ∧ T2Space Tree ∧ LocallyCompactSpace Tree ∧
  SecondCountableTopology Tree ∧ ¬ DiscreteTopology Tree ∧ ¬ Precompact Tree ∧
  CompactSpace ordering.Envelope ∧ T2Space ordering.Envelope ∧
  Action.Greatest.{a} ordering.envelopeAction (ordering.embed 1) ∧
  ∃ M : Set ordering.Envelope, CompactSpace ↥M ∧ T2Space ↥M ∧
    ∃ b : Action Tree ↥M, Action.UniversalMinimal.{a} b ∧
      ∃ e : ordering.Envelope ≃ₜ b.Envelope,
        Canonical ordering.envelopeAction (ordering.embed 1) b e ∧
        ∀ F : ordering.Envelope → b.Envelope,
          Canonical ordering.envelopeAction (ordering.embed 1) b F → F = e

end TruthMines.Results.Pestov
