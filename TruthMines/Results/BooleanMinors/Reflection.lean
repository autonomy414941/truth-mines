module

public import TruthMines.Results.BooleanMinors.Alphabet
public import Mathlib.Algebra.Group.Conj

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
variable {G : Type} [Group G]

namespace Alphabet
variable (E : Alphabet G)

/-- Compare the two complementary settings after changing the reference input. -/
def correction (t : ℤ) := E.a ^ (2*t-1) * E.b ^ (1-t) * E.c ^ (2*t-1) * E.b ^ (-t)

def plan (t : ℤ) := E.correction t ^ t * E.b ^ t

theorem correction_word (t : ℤ) : E.W (E.correction t) :=
  (((E.wzpow .a _).mul (E.wzpow .b _)).mul (E.wzpow E.wc _)).mul (E.wzpow .b _)

theorem plan_word (t : ℤ) : E.W (E.plan t) :=
  (E.wzpow (E.correction_word _) _).mul (E.wzpow .b _)

theorem reflection (t : ℤ) :
    E.a ^ (1-2*t) * E.plan t * E.c ^ (1-2*t) = E.plan (1-t) := by
  let L := E.a ^ (1-2*t)
  let R := E.c ^ (1-2*t)
  let q := E.correction (1-t)
  have he : L * E.b ^ t * R = q * E.b ^ (1-t) := by
    unfold q correction L R
    rw [show 2*(1-t)-1 = 1-2*t by ring, show 1-(1-t) = t by ring, zpow_neg]
    group
  have hh : E.correction t = L⁻¹ * q⁻¹ * L := by
    unfold q correction L
    rw [show 2*(1-t)-1 = 1-2*t by ring, show 1-(1-t) = t by ring,
      show 2*t-1 = -(1-2*t) by ring, zpow_neg,zpow_neg,zpow_neg,zpow_neg]
    group
  change L * (E.correction t ^ t * E.b ^ t) * R = q ^ (1-t) * E.b ^ (1-t)
  have hc : (L⁻¹ * q⁻¹ * L)^t = L⁻¹ * (q⁻¹)^t * L := by
    simpa using (conj_zpow (i := t) (a := L⁻¹) (b := q⁻¹))
  rw [hh,hc]
  calc
    _ = (q⁻¹)^t * (L * E.b ^ t * R) := by group
    _ = _ := by rw [he]; group

theorem plan_period {k : ℕ} (hk : Odd k) (t : ℤ) :
    E.plan (E.scale k * k - t) = E.plan (1-t) := by
  let z := E.scale k * k
  have per (g : G) (hg : E.W g) (a : ℤ) : g ^ (z-a) = g ^ (1-a) := by
    rw [zpow_sub,zpow_sub,E.scale_eq hg hk,zpow_one]
  have hs : E.correction (z-t) = E.correction (1-t) := by
    unfold correction
    have hp (g : G) (hg : E.W g) : g ^ (2*(z-t)-1) = g ^ (2*(1-t)-1) := by
      rw [zpow_sub,zpow_sub,zpow_mul' g 2,zpow_mul' g 2,per g hg]
    rw [hp _ .a,hp _ E.wc,zpow_sub E.b 1 (z-t),per E.b .b,zpow_sub E.b 1 (1-t),
      zpow_neg E.b (z-t),per E.b .b,zpow_neg]
  unfold plan
  rw [hs,per _ (E.correction_word _),per _ .b]

end Alphabet

end TruthMines.Results.BooleanMinors
