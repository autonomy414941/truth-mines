module

public import TruthMines.Results.PairedTrees.Assemble

/-! Every admissible profile supplies a uniform trial that detects
its nonzero total. Querying one edge in the product reveals exactly
one matching edge on each side. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

namespace Population
variable {T A B : Type} {P S : T → Type} [Fintype T] [Fintype A] [Fintype B]
    {a : Model A P} {b : Model B S}

variable [∀ t, Fintype (P t)] [∀ t, Fintype (S t)]

theorem can_grow {s : Letter T} {i : P s.2} {j : S s.2} {N : Profile A B}
    (h : Branch a b atom s i j N) :
    ∀ r v, a.sees r s i → b.sees v s j → CanForce a b r v s N := by
  induction h with
  | grow s i j x y hx hy C _ ih =>
    intro r v hr hv
    let W := fun u => along a b x y u C
    have hc : ∀ u ∈ univ.erase (rev s), CanForce a b x y u (W u) := by
      intro u hu
      exact force_along x y u C fun k l hk hl => ih u (mem_erase.mp hu).1 k l hk hl x y hk hl
    obtain ⟨n, hn⟩ := assemble x y _ W hc
    refine ⟨n + 1, ?_⟩
    intro X Y _ _ d ρ L hd hp h hlen z hz hz' hf
    have hzv : d.carries z s i j := ⟨hz.symm ▸ hr, hz'.symm ▸ hv⟩
    apply hd.ask hp (by omega) hzv hf hx hy
    intro w hw hw' hfr
    let l := ((z, s), w) :: h
    have hfree : ∀ u ∈ univ.erase (rev s), d.Free l w u :=
      fun u hu => hfr.after d (mem_erase.mp hu).1
    apply (hn d hd hp l (by simp only [l, List.length_cons]; omega) w hw hw' hfree).imp
    rintro k ⟨hkeep, hforce⟩
    refine ⟨hfr.descend hkeep, ?_⟩
    have hstep : ∀ ω ∈ pool d.query k, d.query ω (z, s) = w :=
      fun ω hω => mem_pool.mp (hkeep.pool_le hω) ((z, s), w) List.mem_cons_self
    have hh := Forces.parent (show d.live z s from ⟨i, j, hzv⟩) hstep W hforce
    rwa [hw, hw'] at hh

/-- The trial budget depends on the finite test, not on the number of
copies of any type or the prior answers. -/
theorem can_detect {N : Profile A B} (h : ComponentSum a b atom N) :
    ∃ n : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (d : Population a b X Y) {ρ : ℝ} {L : ℕ}, d.Enough ρ L → 0 < ρ →
      ∀ l : Log T X Y, l.length + n ≤ L →
        Trial d.query (ρ ^ 2) (fun k => d.Detects k N) l n := by
  obtain ⟨r, v, C, hc, rfl⟩ := h
  let W := fun u => along a b r v u C
  have ha : ∀ u ∈ univ, CanForce a b r v u (W u) := by
    intro u _
    exact force_along r v u C fun i j hi hj => can_grow (hc u i j hi hj) r v hi hj
  obtain ⟨n, hn⟩ := assemble _ _ _ _ ha
  refine ⟨n, ?_⟩
  intro X Y _ _ _ _ d ρ L hd hp l hl
  obtain ⟨x, hx, hy, hf⟩ := hd.start hp (h := l) (by omega) r v
  apply (hn d hd hp.le l hl x hx hy (fun u _ => hf u)).imp
  rintro k ⟨_, hw⟩
  have hh := Forces.root x W hw
  rwa [hx, hy] at hh

end Population

end TruthMines.Results.PairedTrees
