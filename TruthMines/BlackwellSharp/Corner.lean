module

public import TruthMines.BlackwellSharp.Lower
public import TruthMines.BlackwellSharp.Upper

/-!
# Exact second-order asymptotics of Blackwell's multiplying channel

Fix the reverse rate at 1−d bits per use. The forward boundary in
nats is h(d)/2 + d√d + o(d√d), with h the binary entropy in nats.
In bits the coefficient of d√d is therefore 1/ln 2. Both bounds
use the same operational predicate with independent messages,
fixed block lengths and vanishing joint error.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical

open scoped Topology

/-- Supremal forward rate in nats per channel use, at a reverse
rate of at least 1−d bits per use. -/
def boundary (d : ℝ) := sSup {a : ℝ | Rates a ((1-d)*log 2) 1}

/-- The feedback gain over half the binary entropy has coefficient
one in nats. The deficit d is measured in bits. -/
theorem corner_limit :
    Tendsto (fun d ↦ (boundary d - binEntropy d / 2) / (d * √d)) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨c,hc,hc'⟩ := exists_between hl
    filter_upwards [lower hc',upper (by norm_num : (1:ℝ) < 2),self_mem_nhdsWithin] with d hd hu hp
    have hh : BddAbove {a : ℝ | Rates a ((1-d)*log 2) 1} :=
      ⟨_,fun a ha ↦ hu a ha⟩
    have he : binEntropy d / 2 + c*d*√d ≤ boundary d := le_csSup hh hd
    change 0 < d at hp
    have hv := mul_pos hp (sqrt_pos.mpr hp)
    rw [lt_div_iff₀ hv]
    linarith [mul_lt_mul_of_pos_right hc hv]
  · intro l hl
    obtain ⟨c,hc,hc'⟩ := exists_between hl
    filter_upwards [upper hc,lower (by norm_num : (0:ℝ) < 1),self_mem_nhdsWithin] with d hu hd hp
    have he : boundary d ≤ binEntropy d / 2 + c*d*√d :=
      csSup_le ⟨_,hd⟩ fun a ha ↦ hu a ha
    change 0 < d at hp
    have hv := mul_pos hp (sqrt_pos.mpr hp)
    rw [div_lt_iff₀ hv]
    linarith [mul_lt_mul_of_pos_right hc' hv]

end TruthMines.BMC.Corner.Sharp
