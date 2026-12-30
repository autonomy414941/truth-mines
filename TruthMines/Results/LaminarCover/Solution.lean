module

public import TruthMines.Results.LaminarCover.Statement
import TruthMines.Results.LaminarCover.Cover
import TruthMines.Results.LaminarCover.Packing

/-! Strong duality for laminar covering and a simultaneous threshold test. -/

public section

namespace TruthMines.Results.LaminarCover

open Finset


theorem certificate : Claim.certificate := by
  intro ι α _ _ _ S w x h
  refine ⟨fun hx => ⟨hx.1, extract_certificate h hx⟩, ?_⟩
  rintro ⟨hx, D, hd⟩
  refine ⟨hx, fun y hy => ?_⟩
  have hle := cut_bound hy hd.1
  rw [certified_exact hd] at hle
  exact Int.ofNat_le.mp hle

theorem duality : Claim.duality := by
  intro ι α _ _ _ S w h
  obtain ⟨x, hx⟩ := exists_optimal h w
  obtain ⟨D, hd⟩ := extract_certificate h hx
  refine ⟨x, D, hx, hd.1, certified_exact hd, fun E he => ?_⟩
  rw [certified_exact hd]
  exact cut_bound hx.1 he

theorem orbit : Claim.orbit := by
  intro ι α U _ _ _ S w h hmin
  obtain ⟨u, hu⟩ := hmin
  obtain ⟨x, D, hx, hd, he, _⟩ := duality S (w u) h
  refine ⟨D, hd, fun c => ⟨?_, ?_⟩⟩
  · intro hc v
    apply le_trans (hc u x hx.1)
    rw [← he]
    exact sum_le_sum (fun i _ => hu v i)
  · intro hc v y hy
    exact (hc v).trans (cut_bound hy hd)

end TruthMines.Results.LaminarCover
