import TruthMines.Results.KerrDeSitterKillingObstruction.Statement
import TruthMines.Results.KerrDeSitterKillingObstruction.Barrier
import TruthMines.Results.KerrDeSitterKillingObstruction.Rectangle

namespace TruthMines.Results.KerrDeSitterKillingObstruction

open Set Parameters

theorem obstruction : Claim.obstruction := by
  intro b l u ω h
  by_cases strong : ω ≠ 0 ∧
      ∃ s ∈ Ioo l u, pair (b.metric ![s,0,0,0]) (stationary ω) (stationary ω) < 0
  · obtain ⟨w,s,hs,m⟩ := strong
    obtain ⟨nw,t,ht,neg⟩ := negative h hs w m
    obtain ⟨r,hr,z,ch,v⟩ := select h w nw ht neg
    obtain ⟨n,f⟩ := h.null_form hr z
    exact Or.inl ⟨r,hr,n,fun _ => ⟨f w,fun _ => stable h hr w z ch v⟩⟩
  by_cases zero : ∃ r ∈ Ioo l u, b.N ω r = 0
  · obtain ⟨r,hr,z⟩ := zero
    obtain ⟨n,f⟩ := h.null_form hr z
    exact Or.inl ⟨r,hr,n,fun w => ⟨f w,fun a => (strong ⟨w,a⟩).elim⟩⟩
  push Not at zero
  have pos : ∀ r ∈ Ioo l u, 0 < b.B ω r 0 := fun _ hr => equator_positive h zero hr
  refine Or.inr ⟨?_,barrier h pos⟩
  intro r hr
  rw [b.norm]
  exact div_pos (pos r hr) (mul_pos (sq_pos_of_pos h.xi) (h.sig hr 0))

end TruthMines.Results.KerrDeSitterKillingObstruction
