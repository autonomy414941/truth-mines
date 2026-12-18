module

public import TruthMines.Fili.LastFiber

/-!
# Exact average over a full fiber

All archimedean absolute values on the last fiber exceed one. Thus the
logarithms of its members add without truncation. The product formula
removes the unit on the right, leaving just log p.
-/

@[expose] public noncomputable section

namespace TruthMines.Fili

open Core.NumberTheory.Arith Emb TotallyPadic Real Finset
open scoped Classical

variable {p : Nat.Primes} {b x : A}

def localHeight (x : A) (v : Emb A) := v.logsAff (fun _ : Unit ↦ x)

lemma mean_local (x : A) : mean A (localHeight x) = height x :=
  mean_logsAff Set.finite_range_const

lemma local_high {v : Emb A} (h : 1 ≤ v.abv x) : localHeight x v = log (v.abv x) := by
  have ht := zero_lt_one.trans_le h
  exact le_antisymm (v.logsAff_le (log_nonneg h) (fun _ ↦ (exp_log ht).symm.le))
    ((log_le_iff_le_exp ht).mpr (v.abv_le_exp_logsAff Set.finite_range_const ()))

private lemma local_low {v : Emb A} (h : v.abv x ≤ 1) : localHeight x v = 0 :=
  le_antisymm (v.logsAff_le le_rfl (fun _ ↦ h.trans_eq exp_zero.symm))
    (v.logsAff_nonneg Set.finite_range_const)

private lemma Annulus.sum_at (hp : 7 ≤ p.val) (hb : Annulus p b) (v : Emb A) :
    ∑ x ∈ lastFiber p b, localHeight x v = v.arch (log p.val) + log (v.abv b) := by
  by_cases hv : v.base = none
  · have H : ∏ x ∈ lastFiber p b, v.abv x = p.val * v.abv b := by
      have hh := congrArg v.abv hb.product
      simpa only [map_prod, v.abv.map_neg, map_mul, abv_prime p hv] using hh
    have hh : ∑ x ∈ lastFiber p b, localHeight x v =
        ∑ x ∈ lastFiber p b, log (v.abv x) :=
      sum_congr rfl fun _ hx ↦ local_high (hb.expanding hp hx hv).le
    rw [hh, ← log_prod (fun _ hx ↦ (zero_lt_one.trans (hb.expanding hp hx hv)).ne'),
      H, log_mul (Nat.cast_ne_zero.mpr p.property.ne_zero) (v.abv.pos hb.ne).ne',
      arch, ite_eq_left hv]
  · have hz (x) (hx : x ∈ lastFiber p b) : localHeight x v = 0 :=
      local_low ((Emb.isIntegral_iff _).mp (hb.integral_last hx) v hv)
    rw [sum_eq_zero hz, hb.finite v hv, log_one, arch, ite_eq_right hv, add_zero]

theorem Annulus.sum_height (hp : 7 ≤ p.val) (hb : Annulus p b) :
    ∑ x ∈ lastFiber p b, height x = log p.val := by
  simp_rw [← mean_local]
  rw [← mean_sum, show (fun v ↦ ∑ x ∈ lastFiber p b, localHeight x v) =
    (fun v ↦ v.arch (log p.val) + log (v.abv b)) from funext (hb.sum_at hp),
    mean_add, mean_arch, product_formula, add_zero]

theorem Annulus.small (hp : 7 ≤ p.val) (hb : Annulus p b) :
    ∃ x ∈ lastFiber p b, height x ≤ log p.val / p.val := by
  have hn := card_pos.mp (p.property.pos.trans_eq hb.card_last.symm)
  apply exists_le_of_sum_le (g := fun _ ↦ log p.val / p.val) hn
  rw [hb.sum_height hp, sum_const, hb.card_last, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p.property.ne_zero)]

end TruthMines.Fili
