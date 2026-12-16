module

public import TruthMines.StanleyLimits.Diagonal

/-!
# Upper bounds from many minimal monomials

If the generator count in a box of side M beats a fixed multiple
of (M+1)^(d-1), no decomposition of the ideal can have all spaces
of codimension below d. For the quotient the corresponding cutoff
is d+1, by the diagonal saving.
-/

@[expose] public section

namespace TruthMines.StanleyLimits

open Finset StanleyDeficit AnalyticSpread

variable {W : Type} [Fintype W] {D : Set (W → ℕ)}

def Ceiling (D : Set (W → ℕ)) (d : ℕ) :=
  ∀ P, Decomposes D P → ∃ p ∈ P, p.free.card + d ≤ Fintype.card W

structure Large (D : Set (W → ℕ)) (d : ℕ) (ι : Type) [Fintype ι] (x : ι → W → ℕ)
    (M : ℕ) : Prop where
  distinct : Function.Injective x
  gens : ∀ i, Generator D (x i)
  bound : ∀ i j, x i j ≤ M
  many : d ≠ 0 → overhead W * (M+1)^(d-1) < Fintype.card ι

variable {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → W → ℕ} {d M : ℕ}

theorem Large.ideal (h : Large D d ι x M) : Ceiling D d := by
  classical
  intro P hp
  have pick (i : ι) : ∃ p ∈ P, Near (x i) p := by
    obtain ⟨p, ⟨hm,hc⟩, _⟩ := hp.2 _ (h.gens i).mem
    have hb := hp.1 p hm p.base (fun _ => ⟨le_rfl, fun _ => rfl⟩)
    have he := (h.gens i).minimal _ hb (fun j => (hc j).1)
    exact ⟨p, hm, he.le, fun j => by rw [he]; omega, fun j _ => congrFun he j⟩
  choose p hm hn using pick
  by_contra! hno
  have ht (i) := hno _ (hm i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hd : d ≠ 0 := by
    have := card_le_univ (p i₀).free
    have := ht i₀
    omega
  apply (h.many hd).not_ge
  refine sparse_count (fun i => (p i).free) (fun i => diff (x i) (p i))
    (fun i => reduced (x i) (p i).free 0) ?_ ?_
  · intro i
    apply reduced_sparse (h.bound i)
    have := ht i
    have := card_compl_add_card (p i).free
    omega
  intro i j hf he hv
  apply h.distinct
  refine determine hp (hm i) (hm j) (hn i) (hn j) hf he (fun l hl => ?_)
  have hl' : l ∉ (p j).free := hf ▸ hl
  simpa [reduced, hl, hl'] using congrFun hv l

theorem Large.quotient (h : Large D d ι x M) (hu : Upward D) (h₀ : 0 ∉ D) :
    Ceiling Dᶜ (d+1) := by
  classical
  intro P hp
  choose p hm hn using fun i => near_quotient hp (h.gens i)
    (fun he => h₀ (he ▸ (h.gens i).mem))
  have hne (i) := fixed_exists hu hp (hm i) (hn i) (h.gens i).mem
  by_contra! hno
  have ht (i) : (p i).freeᶜ.card ≤ d := by
    have := hno _ (hm i)
    have := card_compl_add_card (p i).free
    omega
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j,hj⟩ := hne i₀
  have hd : 0 < d := (card_pos.mpr ⟨_,mem_compl.mpr hj⟩).trans_le (ht i₀)
  choose t hl hs using fun i =>
    diagonal_sparse (d := d-1) (h.bound i) ((ht i).trans (by omega)) (hne i)
  apply (h.many hd.ne').not_ge
  refine sparse_count (fun i => (p i).free) (fun i => diff (x i) (p i))
    (fun i => reduced (x i) (p i).free (t i)) hs ?_
  intro i j hf he hv
  apply h.distinct
  exact determine hp (hm i) (hm j) (hn i) (hn j) hf he
    (restore hu hp (hm i) (hm j) (hn i) (hn j) (h.gens i).mem (h.gens j).mem
      hf (hl i) (hl j) hv)

end TruthMines.StanleyLimits
