module

public import TruthMines.SampleCompression.Vote
import Mathlib.Data.Finset.Preimage
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# An equivalent finite problem for linear sample compression

The pools here may contain arbitrary predictors. They need only pass tests
of one prescribed length. For this version, solving the problem on all
finite Boolean tables suffices and is necessary.

The compactness argument follows the principle of Ben-David and Litman
(1998). We use an ultrafilter on finite subdomains to combine the decoders.
The individual finite schemes can disagree on their common subdomains.
-/

@[expose] public section

namespace TruthMines.SampleCompression

open Finset Filter
open scoped Classical

variable {X : Type*} {H : Set (X → Bool)} {d k b : ℕ}

/-- An exact decoder already gives a pool by varying just its side bits. -/
theorem HasScheme.pools {m : ℕ} (scheme : HasScheme H k b)
    (hk : k ≤ m) (hb : b ≤ m) : HasPools H m := by
  obtain ⟨compress, decode, h⟩ := scheme
  let pool (U : Sample X) := univ.image fun bits : Fin b → Bool => decode (U, bits)
  refine ⟨pool, ?_⟩
  intro S hs
  obtain ⟨sub, len, fit⟩ := h S hs
  refine ⟨(compress S).1, sub, len.trans hk, card_image_le.trans ?_, ?_⟩
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
  intro B hB length
  refine ⟨decode (compress S), mem_image.mpr ⟨(compress S).2, mem_univ _, rfl⟩, ?_⟩
  unfold hits
  rw [Multiset.filter_eq_self.mpr fun z hz => fit z (hB z hz)]
  omega

/-- A single bound on finite tables, with a different pool function allowed
for each table. All bit strings of equal finite length form the ambient cube. -/
def FinitePools (A : ℕ) : Prop :=
  ∀ n : ℕ, ∀ F : Set (Fin n → Bool), ∀ d : ℕ,
    F.Nonempty → 1 ≤ d → VC F d → HasPools F (A * d)

private def OnDomain (H : Set (X → Bool)) (k b : ℕ) (T : Finset X)
    (decode : Message X b → X → Bool) : Prop :=
  ∀ S, Realizable H S → (∀ z ∈ S, z.1 ∈ T) →
    ∃ m : Message X b, m.1 ⊆ S ∧ m.1.card ≤ k ∧ Fits (decode m) S

private theorem local_decoder (hne : H.Nonempty) (vc : VC H d)
    (localScheme : ∀ n : ℕ, ∀ F : Set (Fin n → Bool),
      F.Nonempty → VC F d → HasScheme F k b) (T : Finset X) :
    ∃ decode, OnDomain H k b T decode := by
  obtain ⟨upper, D, sh, cardD⟩ := vc
  -- Adding a shattered set keeps the dimension exactly d, even for T empty.
  let R := T ∪ D
  let e : Fin R.card ↪ X := R.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have covers (x : X) (hx : x ∈ R) : ∃ i, e i = x := by
    refine ⟨R.equivFin ⟨x, hx⟩, ?_⟩
    change (R.equivFin.symm (R.equivFin ⟨x, hx⟩)).val = x
    rw [Equiv.symm_apply_apply]
  let F : Set (Fin R.card → Bool) := (fun h => h ∘ e) '' H
  have vF : VC F d := by
    constructor
    · intro V hV
      rw [← card_map e (s := V)]
      apply upper
      intro lab
      obtain ⟨_, ⟨h, hh, rfl⟩, agree⟩ := hV (lab ∘ e)
      refine ⟨h, hh, ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact agree _ hi
    · let V := D.preimage e e.injective.injOn
      have hV : V.map e = D := by
        ext x
        rw [Finset.mem_map]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact mem_preimage.mp hi
        · intro hx
          obtain ⟨i, rfl⟩ := covers x (mem_union_right T hx)
          exact ⟨i, mem_preimage.mpr hx, rfl⟩
      refine ⟨V, ?_, by rw [← card_map e, hV, cardD]⟩
      intro lab
      obtain ⟨h, hh, fit⟩ := sh (Function.extend e lab fun _ => false)
      refine ⟨h ∘ e, ⟨h, hh, rfl⟩, ?_⟩
      intro i hi
      exact (fit _ (mem_preimage.mp hi)).trans (e.injective.extend_apply _ _ _)
  obtain ⟨compress, decode, ok⟩ := localScheme _ F (hne.image _) vF
  let recMap := e.prodMap (Function.Embedding.refl Bool)
  let pull (S : Sample X) := S.preimage recMap recMap.injective.injOn
  let run (m : Message X b) :=
    Function.extend e (decode (pull m.1, m.2)) fun _ => false
  refine ⟨run, ?_⟩
  rintro S ⟨h, hh, fit⟩ hT
  have real : Realizable F (pull S) :=
    ⟨h ∘ e, ⟨h, hh, rfl⟩, fun z hz => fit (recMap z) (mem_preimage.mp hz)⟩
  let m := compress (pull S)
  obtain ⟨sub, len, agree⟩ := ok _ real
  refine ⟨(m.1.map recMap, m.2), ?_, by simpa [m] using len, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact mem_preimage.mp (sub hy)
  · rintro ⟨x, y⟩ hxy
    obtain ⟨i, rfl⟩ := covers x (mem_union_left _ (hT _ hxy))
    have hi : (i, y) ∈ pull S := mem_preimage.mpr hxy
    change Function.extend e (decode (pull (m.1.map recMap), m.2)) _ (e i) = y
    rw [e.injective.extend_apply, show pull (m.1.map recMap) = m.1 from preimage_map _ _]
    exact agree _ hi

private theorem compact_decoder
    (localCover : ∀ T : Finset X, ∃ decode, OnDomain H k b T decode) : HasScheme H k b := by
  obtain ⟨run, hrun⟩ := Classical.axiomOfChoice localCover
  let f := Ultrafilter.of (atTop : Filter (Finset X))
  have settle (m : Message X b) (x : X) :
      ∃ y : Bool, ∀ᶠ T in (f : Filter (Finset X)), run T m x = y := by
    let eval := fun T => run T m x
    obtain ⟨y, hy⟩ := (f.map eval).eq_pure_of_finite
    refine ⟨y, ?_⟩
    change eval ⁻¹' {y} ∈ f
    rw [← Ultrafilter.mem_map, hy, Ultrafilter.mem_pure]
    exact Set.mem_singleton y
  let decode := fun m x => (settle m x).choose
  apply hasScheme_of_cover decode
  intro S hS
  let messages : Set (Message X b) := (↑S.powerset : Set (Sample X)) ×ˢ Set.univ
  let good (m : Message X b) := {T | m.1.card ≤ k ∧ Fits (run T m) S}
  have eventuallyGood : (⋃ m ∈ messages, good m) ∈ f := by
    apply Ultrafilter.of_le atTop
    refine (eventually_ge_atTop (S.image Prod.fst)).mono ?_
    intro T hT
    obtain ⟨m, hm, len, fit⟩ := hrun T S hS fun z hz => hT (mem_image_of_mem _ hz)
    exact Set.mem_iUnion₂.mpr ⟨m, ⟨mem_powerset.mpr hm, Set.mem_univ _⟩, len, fit⟩
  have fin : messages.Finite := S.powerset.finite_toSet.prod Set.finite_univ
  obtain ⟨m, hm, event⟩ := (Ultrafilter.finite_biUnion_mem_iff fin).mp eventuallyGood
  have ok : ∀ᶠ T in (f : Filter (Finset X)), m.1.card ≤ k ∧ Fits (run T m) S := event
  refine ⟨m, mem_powerset.mp hm.1, ok.exists.choose_spec.1, ?_⟩
  intro z hz
  obtain ⟨T, ⟨_, fit⟩, eq⟩ := (ok.and (settle m z.1).choose_spec).exists
  exact eq.symm.trans (fit z hz)

/-- A common pair of budgets on all finite tables of dimension `d`
works on arbitrary domains of that dimension. -/
theorem of_finite_schemes (hne : H.Nonempty) (vc : VC H d)
    (finite : ∀ n : ℕ, ∀ F : Set (Fin n → Bool),
      F.Nonempty → VC F d → HasScheme F k b) : HasScheme H k b :=
  compact_decoder (local_decoder hne vc finite)

/-- Finite tables suffice for every domain, without an assumption about the
form of a predictor in a pool. -/
theorem FinitePools.linear {A : ℕ} (pools : FinitePools A) (ha : 1 ≤ A) :
    LinearCompression := by
  refine ⟨35 * A, by omega, ?_⟩
  intro X H d hn hd hv
  refine ⟨9 * (A * d), 26 * (A * d), by rw [Nat.mul_assoc]; omega, ?_⟩
  exact of_finite_schemes hn hv fun n F hF vF =>
    (pools n F d hF hd vF).scheme (Nat.mul_pos ha hd)

/-- No loss in the conjecture up to the absolute constant. -/
theorem linear_iff_finite_pools :
    LinearCompression.{0} ↔ ∃ A : ℕ, 1 ≤ A ∧ FinitePools A := by
  constructor
  · rintro ⟨C, hC, compression⟩
    refine ⟨C, hC, ?_⟩
    intro n F d hn hd hv
    obtain ⟨k, b, bound, scheme⟩ := compression _ F d hn hd hv
    exact scheme.pools (by omega) (by omega)
  · rintro ⟨A, hA, pools⟩
    exact pools.linear hA

end TruthMines.SampleCompression
