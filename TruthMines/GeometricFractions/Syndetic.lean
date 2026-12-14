module

public import TruthMines.GeometricFractions.Profiles

/-!
# Finding a separating profile

For any finite family, compactness gives a simultaneous limit of the
successive gap ratios and the columns of letters. Syndetic activity
and separation survive this limit.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open TruthMines.ContinuedFractions

variable {u : ℕ → ℕ} {a : ℤ} {I : Type} {d : I → ℕ → ℤ}

/-- Every block of B+1 successive indices meets the predicate. -/
def Syndetic (P : ℕ → Prop) := ∃ B, ∀ n : ℕ, ∃ j : ℕ, j ≤ B ∧ P (n+j)

/-- Departures from the background and pairwise distinctions have
bounded gaps in grid indices. Bounds may depend on the pair. -/
structure Separated (u : ℕ → ℕ) (a : ℤ) (d : I → ℕ → ℤ) : Prop where
  active : ∀ i, Syndetic (fun n => d i (u n) ≠ a)
  separate : ∀ i k, i ≠ k → Syndetic (fun n => d i (u n) ≠ d k (u n))

private theorem survive {P Q : ℕ → Prop} {p : ℕ → ℕ} (h : Syndetic P)
    (he : ∀ j, ∀ᶠ n in atTop, P (p n+j+1) → Q j) : ∃ᶠ j in atTop, Q j := by
  obtain ⟨B,hB⟩ := h
  rw [frequently_atTop]
  intro j
  have hf : ∀ᶠ n in atTop, ∀ i ∈ range (B+1), P (p n+(j+i)+1) → Q (j+i) :=
    (eventually_all_finset _).mpr fun i _ => he (j+i)
  obtain ⟨n,hn⟩ := hf.exists
  obtain ⟨i,hi,hp⟩ := hB (p n+j+1)
  exact ⟨j+i,Nat.le_add_right _ _,hn _ (mem_range.mpr (Nat.lt_succ_of_le hi))
    (by rwa [show p n+(j+i)+1 = p n+j+1+i by omega])⟩

private theorem extract [Fintype I] (hd : ∀ i, Sparse u a (d i))
    {B : ℕ} {q : ℕ → ℕ} (hq : ∀ n, q n ≤ B) :
    ∃ (p : ℕ → ℕ) (x : ℕ → ℕ × (I → ℤ)), StrictMono p ∧
      ∀ j, ∀ᶠ n in atTop, (q (p n+j), fun i => d i (u (p n+j+1))) = x j := by
  let S := Set.Iic B ×ˢ {f : I → ℤ | ∀ i, f i ∈ Set.range (d i)}
  have hs : S.Finite := by
    refine (Set.finite_Iic B).prod (Set.Finite.pi' ?_)
    intro i
    obtain ⟨_,hb⟩ := (hd i).bounded
    exact hb.finite
  let X (n j : ℕ) := (q (n+j), fun i => d i (u (n+j+1)))
  have hc := isCompact_pi_infinite (fun _ : ℕ => hs.isCompact)
  obtain ⟨x,_,p,hp,hx⟩ := hc.tendsto_subseq (x := X)
    (fun n j => ⟨hq _,fun i => Set.mem_range_self _⟩)
  refine ⟨p,x,hp,fun j => ?_⟩
  have h := tendsto_pi_nhds.mp hx j
  exact h.eventually (isOpen_discrete {x j} |>.mem_nhds (Set.mem_singleton _))

theorem Geometric.limit [Fintype I] (hu : Geometric u)
    (hd : ∀ i, Sparse u a (d i)) (hl : ∀ n i, a ≤ d i (u n)) :
    Nonempty (LimitProfile u a d) := by
  obtain ⟨B,hB⟩ := hu.ratios
  choose q hq hq' he using hB
  obtain ⟨p,x,hp,hx⟩ := extract hd hq'
  have hg (j : ℕ) : ∀ᶠ n in atTop, q (p n+j) = (x j).1 :=
    (hx j).mono fun _ h => congrArg Prod.fst h
  have ho (j : ℕ) (i : I) : ∀ᶠ n in atTop, d i (u (p n+j+1)) = (x j).2 i :=
    (hx j).mono fun _ h => congrFun (congrArg Prod.snd h) i
  refine ⟨⟨p,hp.tendsto_atTop,fun j => (x j).1,?_,?_,fun j => (x j).2,ho,?_⟩⟩
  · intro j
    obtain ⟨n,hn⟩ := (hg j).exists
    exact hn ▸ hq (p n+j)
  · intro j
    filter_upwards [hg j] with n hn
    rw [← hn,he]
  · intro j i
    obtain ⟨n,hn⟩ := (ho j i).exists
    exact hn ▸ hl (p n+j+1) i

theorem Separated.profile [Fintype I] (hs : Separated u a d) (hu : Geometric u)
    (hd : ∀ i, Sparse u a (d i)) (hl : ∀ n i, a ≤ d i (u n)) :
    Nonempty (Profile u a d) := by
  obtain ⟨s⟩ := hu.limit hd hl
  refine ⟨⟨s,?_,?_⟩⟩
  · intro i
    refine survive (p := s.p) (hs.active i) fun j => ?_
    filter_upwards [s.occurs j i] with _ hh using fun h => hh ▸ h
  · intro i k hik
    refine survive (p := s.p) (hs.separate i k hik) fun j => ?_
    filter_upwards [s.occurs j i,s.occurs j k] with _ hi hk using fun h => by rwa [← hi,← hk]

end TruthMines.GeometricFractions
