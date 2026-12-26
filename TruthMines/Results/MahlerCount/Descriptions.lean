module

public import TruthMines.Results.MahlerCount.Unique

/-!
# From uniqueness to a bound by the size of the description space
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


def words (d S : ℕ) : Finset (Word d S) :=
  Fintype.piFinset (fun _ => alphabet d)

def patches (d S : ℕ) : Finset (Finset (ℕ × ℤ)) :=
  (patchRange d).powerset.filter fun A => A.card ≤ 101 * slots d S

abbrev Description (d S : ℕ) := ℤ × Word d S × Finset (ℕ × ℤ) × Finset Query

def descriptions (d S t : ℕ) : Finset (Description d S) :=
  ints d ×ˢ words d S ×ˢ patches d S ×ˢ records (tests d S) (test d S t)

def classAt (d S t : ℕ) (T : ℝ) (p : Polynomial ℤ) : Prop :=
  ∃ P : RootData d T p, (large P.z S).card ≤ t

variable {d S t : ℕ} {T : ℝ}

theorem Fine.bound (h : Fine d S T) : T ≤ d := by
  have ht := h.height
  have hs : (S:ℝ) ≤ d := by exact_mod_cast h.le
  have hh : T ≤ T^3 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ 3)
  linarith [h.separation]

theorem class_card (h : Fine d S T) (s : Finset (Polynomial ℤ))
    (hs : ∀ p ∈ s, classAt d S t T p) :
    s.card ≤ (descriptions d S t).card := by
  have hex : ∀ p : s, ∃ P : RootData d T p.val, ∃ w : Word d S,
      (large P.z S).card ≤ t ∧ IsSample P.z S w := by
    intro p
    obtain ⟨P, hp⟩ := hs p.val p.property
    obtain ⟨w, hw⟩ := sample_exists P.z h.pos h.le
    exact ⟨P, w, hp, hw⟩
  choose P w hw using hex
  let f (p : s) : Description d S :=
    (p.val.leadingCoeff, w p, patch p.val (P p).z S (w p), bits (P p).z S t)
  have hf : ∀ p : s, f p ∈ descriptions d S t := by
    intro p
    obtain ⟨_, hw'⟩ := hw p
    have hl := (P p).bounded.trans h.bound
    rw [Complex.norm_intCast] at hl
    refine mem_product.mpr ⟨mem_ints hl, mem_product.mpr ⟨Fintype.mem_piFinset.mpr hw'.1,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (patch_subset h.degree ..),
        ?_⟩, mem_records ..⟩⟩⟩
    exact card_image_le.trans (rare_card h.pos h.upper hw')
  apply card_le_card_of_injective (f := fun p => ⟨f p, hf p⟩)
  intro p q hh
  have he : f p = f q := congrArg Subtype.val hh
  simp only [f, Prod.mk.injEq] at he
  obtain ⟨hl, hh', hp, hb⟩ := he
  have hq := (hw q).2
  rw [← hh'] at hp hq
  exact Subtype.ext (unique h (P p) (P q) (hw p).2 hq (hw p).1 (hw q).1 hl hb hp)

end TruthMines.Results.MahlerCount
