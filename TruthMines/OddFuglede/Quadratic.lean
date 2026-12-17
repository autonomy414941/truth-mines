module

public import TruthMines.OddFuglede.RowExclusive
public import TruthMines.OddFuglede.Extension

/-!
# Quadratic-prime extensions for prescribed odd spectral cardinalities

When an odd prime `p` satisfies `R < p^2` (rather than `R < p`) and is coprime to the
preceding odd part `R`, adjoining an arbitrary power `p^n` preserves and reflects the
common-complement property at prescribed odd spectral sizes `p^n * k₀` above the
quadratic threshold `(R + p)^2 < 4 * p^2 * k₀`, uniformly in the binary factor `2^a`.
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

section QuadraticDigitErasure

variable {p m a R n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : I → ℤ} {B : J → ℤ}

lemma Pair.quadratic_thin [NeZero p] [NeZero m] [NeZero R]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hk_odd : Odd (Fintype.card I))
    (hR_lt : R < p ^ 2) (hk_gt : m * (R + p) ^ 2 < 4 * p * Fintype.card I)
    {w : ℂ} (hz : IsPrimitiveRoot w (p * m * (2 ^ a * R)))
    (u : ZMod p) (x : ZMod m) (t s : ZMod p) (i j : Class p A u) :
    block w (p * m) B (assemble x t) (A i.val - A j.val) =
      block w (p * m) B (assemble x s) (A i.val - A j.val) := by
  have h2p : (2 : ℕ).Coprime p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')
  have hb_cop : p.Coprime (2 ^ a * R) := (h2p.symm.pow_right a).mul_right hR_cop
  obtain ⟨c, h1, h2⟩ := splitter (prime_step hb_cop hm)
  have he := (same_iff _ _ _).mpr (i.property.trans j.property.symm)
  rw [strip_eq h2 hz h.pos.ne', strip_eq h2 hz h.pos.ne' (assemble x s),
    scale_phase (assembled x t s) h2 he hz h.pos.ne']
  have hlock :=
    (h.quadratic_lock hp ho hm hR_odd hR_cop hk_odd hR_lt hk_gt).2.2.2 h1 h2 hz u x t s
  congr 1
  exact congrArg (fun M => M i j) hlock

lemma Pair.quadratic_selected [NeZero p] [NeZero m] [NeZero R]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hk_odd : Odd (Fintype.card I))
    (hR_lt : R < p ^ 2) (hk_gt : m * (R + p) ^ 2 < 4 * p * Fintype.card I)
    (u : ZMod p) (f : ZMod m → ZMod p) :
    Ortho ℂ (m * (2 ^ a * R)) (child p A u) (takeLabel B f) := by
  intro z hz i j ne
  have hn := h.modulus
  rw [mul_assoc] at hn
  obtain ⟨w, hw, rfl⟩ := lift_root hn hz
  rw [← mul_assoc] at hw
  have he := h.rows w hw i.val j.val (fun e => ne (Subtype.ext e))
  rw [sum_blocks (p := p) (m := m)] at he
  apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [mul_zero, ← he, Fintype.sum_sigma, mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = (p : ℂ) * block w (p * m) B (assemble x (f x)) (A i.val - A j.val) := by
      rw [block_sum]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [delta_child i j, mul_assoc, zpow_mul w (p : ℤ), zpow_natCast]
      rfl
    _ = _ := by
      have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun t _ =>
        h.quadratic_thin hp ho hm hR_odd hR_cop hk_odd hR_lt hk_gt hw u x t (f x) i j)
      rw [hh, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

lemma Pair.quadratic_erase [NeZero p] [NeZero m] [NeZero R]
    (h : Pair ℂ (p * m * (2 ^ a * R)) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hk_odd : Odd (Fintype.card I))
    (hR_lt : R < p ^ 2) (hk_gt : m * (R + p) ^ 2 < 4 * p * Fintype.card I)
    (u : ZMod p) (f : ZMod m → ZMod p) :
    p * Fintype.card (Class p A u) = Fintype.card I ∧
      Fintype.card J = p * Fintype.card (Pick B f) ∧
      Pair ℂ (m * (2 ^ a * R)) (child p A u) (takeLabel B f) := by
  obtain ⟨_, hlow, heven, _⟩ :=
    h.quadratic_lock hp ho hm hR_odd hR_cop hk_odd hR_lt hk_gt
  have hf_cnt := heven.count f
  have hn := h.modulus
  rw [mul_assoc, Nat.cast_mul] at hn
  have hk := h.size
  rw [hf_cnt, Nat.cast_mul] at hk
  have hcard_sub : Fintype.card (Class p A u) = Fintype.card (Pick B f) :=
    Nat.eq_of_mul_eq_mul_left hp.pos ((hlow u).trans (h.card.trans hf_cnt))
  exact ⟨hlow u, hf_cnt, ⟨right_ne_zero_of_mul hn, right_ne_zero_of_mul hk, hcard_sub,
    h.quadratic_selected hp ho hm hR_odd hR_cop hk_odd hR_lt hk_gt u f⟩⟩

lemma Pair.quadratic_pow_dvd_card
    (hp : p.Prime) (ho : 2 < p)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hR_lt : R < p ^ 2) :
    ∀ (n : ℕ) {I J : Type} [Fintype I] [Fintype J] {A : I → ℤ} {B : J → ℤ},
      Pair ℂ (p ^ n * (2 ^ a * R)) A B →
      Odd (Fintype.card I) →
      p ^ n * (R + p) ^ 2 < 4 * p ^ 2 * Fintype.card I →
      p ^ n ∣ Fintype.card I
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, I, J, _, _, A, B, h, hk_odd, hk_gt => by
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      have : NeZero R := ⟨(Odd.pos hR_odd).ne'⟩
      rw [pow_succ'] at h
      have hm_gt : p ^ n * (R + p) ^ 2 < 4 * p * Fintype.card I := by
        have h1 : p * (p ^ n * (R + p) ^ 2) < p * (4 * p * Fintype.card I) := by
          calc
            p * (p ^ n * (R + p) ^ 2) = p ^ (n + 1) * (R + p) ^ 2 := by
              rw [pow_succ']; ring
            _ < 4 * p ^ 2 * Fintype.card I := hk_gt
            _ = p * (4 * p * Fintype.card I) := by ring
        exact lt_of_mul_lt_mul_left h1 (Nat.zero_le p)
      obtain ⟨hlow0, _, hpair'⟩ :=
        h.quadratic_erase hp ho (n := n) rfl hR_odd hR_cop hk_odd hR_lt hm_gt 0 (fun _ => 0)
      have hk0_odd : Odd (Fintype.card (Class p A 0)) :=
        Odd.of_dvd_nat hk_odd ⟨p, by rw [← hlow0, mul_comm]⟩
      have hk0_gt : p ^ n * (R + p) ^ 2 < 4 * p ^ 2 * Fintype.card (Class p A 0) := by
        calc
          p ^ n * (R + p) ^ 2 < 4 * p * Fintype.card I := hm_gt
          _ = 4 * p * (p * Fintype.card (Class p A 0)) := by rw [← hlow0]
          _ = 4 * p ^ 2 * Fintype.card (Class p A 0) := by ring
      have hdvd_n := Pair.quadratic_pow_dvd_card hp ho hR_odd hR_cop hR_lt n
        hpair' hk0_odd hk0_gt
      rw [pow_succ', ← hlow0]
      exact mul_dvd_mul_left p hdvd_n

/-- In `ZMod (2^a * (p^n * R))` with `R < p^2` odd and prime to `p`, every spectral set
of odd cardinality above `(p^n * (R + p)^2) / (4 * p^2)` has cardinality divisible by
the full prime power `p^n`. -/
theorem quadratic_pow_dvd_card {p R a n : ℕ}
    (hp : p.Prime) (ho : 2 < p)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hR_lt : R < p ^ 2)
    {S T : Finset (ZMod (2 ^ a * (p ^ n * R)))} (hs : IsSpectralPair S T)
    (hk_odd : Odd S.card)
    (hk_gt : p ^ n * (R + p) ^ 2 < 4 * p ^ 2 * S.card) :
    p ^ n ∣ S.card := by
  let N := 2 ^ a * (p ^ n * R)
  have hN_ne : N ≠ 0 :=
    mul_ne_zero (pow_ne_zero a (by decide))
      (mul_ne_zero (pow_ne_zero n hp.ne_zero) (Odd.pos hR_odd).ne')
  have : NeZero N := ⟨hN_ne⟩
  have hT_ne : Fintype.card T ≠ 0 := by
    rw [Fintype.card_coe, ← hs.2.1]
    exact (card_pos.mpr hs.1).ne'
  have hpair : Pair ℂ (p ^ n * (2 ^ a * R)) (labels S) (labels T) := by
    rw [show p ^ n * (2 ^ a * R) = N by dsimp [N]; ring]
    exact hs.labels_spec.pair hN_ne hT_ne
  have hdvd := Pair.quadratic_pow_dvd_card hp ho hR_odd hR_cop hR_lt n hpair
    (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe])
  rwa [Fintype.card_coe] at hdvd

end QuadraticDigitErasure

section PrescribedSizeCommon

/-- Every spectrum of prescribed cardinality `k` in `ZMod N` admits a single translation
set tiling `ZMod N` simultaneously with every spatial partner of that spectrum. -/
def SharedSize (k N : ℕ) : Prop :=
  ∀ T : Finset (ZMod N), T.card = k →
    ∃ D : Finset (ZMod N), ∀ S, IsSpectralPair S T → Tiles S D

/-- Integer-label common-complement property at prescribed cardinality `k`. -/
def CommonSize (k N : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (A : I → ℤ), Fintype.card I = k →
    ∃ (L : Type) (_ : Fintype L) (D : L → ℤ),
      ∀ {J : Type} [Fintype J] (B : J → ℤ), Pair ℂ N A B → Complete N B D

lemma Shared.sharedSize {ℓ N k : ℕ} (h : Shared ℓ N) (hk : ¬ ℓ ∣ k) :
    SharedSize k N := by
  intro T hT
  obtain ⟨D, hD⟩ := h T
  exact ⟨D, fun S hs => hD S hs (by rwa [hs.2.1, hT])⟩

lemma SharedSize.commonSize {k N : ℕ} [NeZero N] (h : SharedSize k N) :
    CommonSize k N := by
  intro I _ A hI
  by_cases hcnt : (residues N A).card = k
  · obtain ⟨D, ht⟩ := h (residues N A) hcnt
    refine ⟨D, inferInstance, labels D, ?_⟩
    intro J _ B H
    exact Tiles.complete H.flip.sep (ht _ (H.flip.cyclic H.flip.sep H.sep))
  · refine ⟨Unit, inferInstance, fun _ => 0, ?_⟩
    intro J _ B H
    exact False.elim (hcnt (H.sep.count.trans hI))

lemma CommonSize.sharedSize {k N : ℕ} [NeZero N] (h : CommonSize k N) :
    SharedSize k N := by
  intro T hT
  obtain ⟨L, _, D, hd⟩ := h (labels T) ((Fintype.card_coe T).trans hT)
  refine ⟨residues N D, ?_⟩
  intro S hs
  have ht : Fintype.card T ≠ 0 := by
    rw [Fintype.card_coe, ← hs.2.1]
    exact (card_pos.mpr hs.1).ne'
  have H := hs.labels_spec.pair (NeZero.ne N) ht
  exact (hd (labels S) H.flip).tiles

lemma CommonSize.quadratic_step {p m a R n k₀ : ℕ} [NeZero p] [NeZero m] [NeZero R]
    (hp : p.Prime) (ho : 2 < p) (hm : m = p ^ n)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hR_lt : R < p ^ 2)
    (hk_odd : Odd k₀) (hk_gt : m * (R + p) ^ 2 < 4 * p * (p * k₀))
    (ih : CommonSize k₀ (m * (2 ^ a * R))) :
    CommonSize (p * k₀) (p * m * (2 ^ a * R)) := by
  have h2p : (2 : ℕ).Coprime p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho.ne')
  have hb_cop : p.Coprime (2 ^ a * R) := (h2p.symm.pow_right a).mul_right hR_cop
  obtain ⟨c, hs, hd⟩ := splitter (prime_step hb_cop hm)
  intro I _ A hI
  have hpk_odd : Odd (Fintype.card I) := by
    rw [hI]
    exact (hp.odd_of_ne_two ho.ne').mul hk_odd
  have hpk_gt : m * (R + p) ^ 2 < 4 * p * Fintype.card I := by
    rwa [hI]
  by_cases h0 : Fintype.card (Class p A 0) = k₀
  · obtain ⟨L, _, D, hD⟩ := ih (child p A 0) h0
    refine ⟨L, inferInstance, sectionD m c D, ?_⟩
    intro J _ B h
    have hs' := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right p m)) hs
    apply Complete.selectors hs' hd
    intro f
    obtain ⟨_, hf_cnt, hf_pair⟩ :=
      h.quadratic_erase hp ho hm hR_odd hR_cop hpk_odd hR_lt hpk_gt 0 f
    exact ⟨hf_cnt, hD (takeLabel B f) hf_pair⟩
  · refine ⟨Unit, inferInstance, fun _ => 0, ?_⟩
    intro J _ B h
    have hlow0 := (h.quadratic_lock hp ho hm hR_odd hR_cop hpk_odd hR_lt hpk_gt).2.1 0
    rw [hI] at hlow0
    exact False.elim (h0 (Nat.eq_of_mul_eq_mul_left hp.pos hlow0))

theorem CommonSize.adjoin_quadratic {p R a k₀ : ℕ}
    (hp : p.Prime) (ho : 2 < p)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hR_lt : R < p ^ 2)
    (hk₀_odd : Odd k₀) (hk₀_gt : (R + p) ^ 2 < 4 * p ^ 2 * k₀)
    (ih : CommonSize k₀ (2 ^ a * R)) (n : ℕ) :
    CommonSize (p ^ n * k₀) (2 ^ a * (p ^ n * R)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero R := ⟨(Odd.pos hR_odd).ne'⟩
  rw [show 2 ^ a * (p ^ n * R) = p ^ n * (2 ^ a * R) by ring]
  induction n with
  | zero =>
      intro I _ A hI
      simpa using ih A (by simpa using hI)
  | succ n ih' =>
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      rw [pow_succ', mul_assoc p (p ^ n) k₀]
      have hkn_odd : Odd (p ^ n * k₀) :=
        ((hp.odd_of_ne_two ho.ne').pow).mul hk₀_odd
      have hkn_gt : p ^ n * (R + p) ^ 2 < 4 * p * (p * (p ^ n * k₀)) := by
        calc
          p ^ n * (R + p) ^ 2 < p ^ n * (4 * p ^ 2 * k₀) :=
            Nat.mul_lt_mul_of_pos_left hk₀_gt (pow_pos hp.pos n)
          _ = 4 * p * (p * (p ^ n * k₀)) := by ring
      intro I _ A hI
      exact CommonSize.quadratic_step (n := n) (a := a) (m := p ^ n)
        hp ho rfl hR_odd hR_cop hR_lt hkn_odd hkn_gt ih' A hI

theorem SharedSize.adjoin_quadratic {p R a k₀ : ℕ}
    (hp : p.Prime) (ho : 2 < p)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hR_lt : R < p ^ 2)
    (hk₀_odd : Odd k₀) (hk₀_gt : (R + p) ^ 2 < 4 * p ^ 2 * k₀)
    (ih : SharedSize k₀ (2 ^ a * R)) (n : ℕ) :
    SharedSize (p ^ n * k₀) (2 ^ a * (p ^ n * R)) := by
  have hR_ne : R ≠ 0 := (Odd.pos hR_odd).ne'
  have : NeZero (2 ^ a * R) := ⟨mul_ne_zero (pow_ne_zero a (by decide)) hR_ne⟩
  have : NeZero (2 ^ a * (p ^ n * R)) :=
    ⟨mul_ne_zero (pow_ne_zero a (by decide))
      (mul_ne_zero (pow_ne_zero n hp.ne_zero) hR_ne)⟩
  exact CommonSize.sharedSize
    (CommonSize.adjoin_quadratic hp ho hR_odd hR_cop hR_lt hk₀_odd hk₀_gt ih.commonSize n)

end PrescribedSizeCommon

section PrescribedSizeDescent

def expandA (d : ℕ) {I : Type} (A : I → ℤ) (x : I × ZMod d) : ℤ :=
  (d : ℤ) * A x.1 + (x.2.cast : ℤ)

lemma Pair.product_lift {d N : ℕ} [NeZero d] {I J : Type} [Fintype I] [Fintype J]
    {A : I → ℤ} {B : J → ℤ} (h : Pair ℂ N A B)
    (C : J → ℤ) (hc : ∀ j, (C j : ZMod N) = B j) :
    Pair ℂ (d * N) (expandA d A) (spread d N C) := by
  have hd_ne : d ≠ 0 := NeZero.ne d
  have hn : d * N ≠ 0 := mul_ne_zero hd_ne h.pos.ne'
  refine ⟨by exact_mod_cast hn, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    exact mul_ne_zero h.size (by exact_mod_cast hd_ne)
  · rw [Fintype.card_prod, Fintype.card_prod, h.card]
  · intro z hz ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ ne
    have hz_ne : z ≠ 0 := hz.ne_zero hn
    let Δ : ℤ := expandA d A (i₁, u₁) - expandA d A (i₂, u₂)
    change ∑ q : J × ZMod d, z ^ (Δ * spread d N C q) = 0
    have hfactor : (∑ q : J × ZMod d, z ^ (Δ * spread d N C q)) =
        (∑ j : J, z ^ (Δ * C j)) * ∑ v : ZMod d, (z ^ N) ^ (Δ * (v.cast : ℤ)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [spread]
      rw [← zpow_natCast z N, ← zpow_mul, ← zpow_add₀ hz_ne]
      congr 1
      ring
    rw [hfactor]
    by_cases hu : u₁ = u₂
    · subst hu
      have hi : i₁ ≠ i₂ := fun e => ne (Prod.ext e rfl)
      have hw : IsPrimitiveRoot (z ^ d) N := hz.pow (Nat.pos_of_ne_zero hn) rfl
      have hΔ_eq : Δ = (d : ℤ) * (A i₁ - A i₂) := by
        dsimp [Δ, expandA]
        ring
      have hfirst0 : (∑ j : J, z ^ (Δ * C j)) = 0 := by
        rw [← h.rows (z ^ d) hw i₁ i₂ hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hΔ_eq, mul_assoc, zpow_mul, zpow_natCast]
        apply phase_eq hw h.pos.ne'
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right ((same_iff _ _ _).mpr (hc j)) _
      rw [hfirst0, zero_mul]
    · have hζd : IsPrimitiveRoot (z ^ N) d :=
        hz.pow (Nat.pos_of_ne_zero hn) (mul_comm d N)
      have hndvd : ¬ (d : ℤ) ∣ Δ := by
        intro hd_Δ
        apply hu
        apply cast_sep d
        have hdiff : (u₁.cast : ℤ) - u₂.cast = Δ - (d : ℤ) * (A i₁ - A i₂) := by
          dsimp [Δ, expandA]
          ring
        rw [hdiff]
        exact dvd_sub hd_Δ (dvd_mul_right (d : ℤ) _)
      have hζΔ : (z ^ N) ^ Δ ≠ 1 := fun h1 => hndvd ((root_eq hζd Δ).mp h1)
      let S_v := ∑ v : ZMod d, (z ^ N) ^ (Δ * (v.cast : ℤ))
      change (∑ j : J, z ^ (Δ * C j)) * S_v = 0
      have hζd_ne : z ^ N ≠ 0 := hζd.ne_zero hd_ne
      have hshift : S_v = (z ^ N) ^ Δ * S_v := by
        calc
          S_v = ∑ v : ZMod d, (z ^ N) ^ (Δ * (((v + 1 : ZMod d).cast : ℤ))) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod d))
              (fun v : ZMod d => (z ^ N) ^ (Δ * (v.cast : ℤ)))).symm
          _ = ∑ v : ZMod d, (z ^ N) ^ Δ * (z ^ N) ^ (Δ * (v.cast : ℤ)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← zpow_add₀ hζd_ne]
            apply phase_eq hζd hd_ne
            have hv1 : (d : ℤ) ∣ (((v + 1 : ZMod d).cast : ℤ) - ((v.cast : ℤ) + 1)) := by
              rw [same_iff]
              push_cast
              simp
            convert dvd_mul_of_dvd_right hv1 Δ using 1
            ring
          _ = (z ^ N) ^ Δ * S_v := by rw [← Finset.mul_sum]
      have hmul0 : ((z ^ N) ^ Δ - 1) * S_v = 0 := by linear_combination -hshift
      have hSv0 : S_v = 0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζΔ)
      rw [hSv0, mul_zero]

lemma Complete.of_spread_lifts {d N : ℕ} [NeZero d] {J L : Type} [Fintype J] [Fintype L]
    (B : J → ℤ) (D : L → ℤ)
    (h : ∀ C : J → ℤ, (∀ j, (C j : ZMod N) = B j) → Complete (d * N) (spread d N C) D) :
    Complete N B D := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  constructor
  · have hsize := (h B (fun _ => rfl)).size
    rw [Fintype.card_prod, ZMod.card] at hsize
    have hsize' : d * (Fintype.card J * Fintype.card L) = d * N := by
      calc
        d * (Fintype.card J * Fintype.card L) =
          (Fintype.card J * d) * Fintype.card L := by ring
        _ = d * N := hsize
    exact Nat.eq_of_mul_eq_mul_left hd_pos hsize'
  · intro i j x y hd
    have hij : i = j := by
      by_contra ne
      let C : J → ℤ := fun a => if a = i then B j + D y - D x else B a
      have hc : ∀ a, (C a : ZMod N) = B a := by
        intro a
        by_cases ha : a = i
        · subst ha
          dsimp [C]
          simp only [↓reduceIte]
          apply (same_iff _ _ _).mp
          convert hd.neg_right using 1
          ring
        · simp [C, ha]
      have hzero : spread d N C (i, (0 : ZMod d)) - spread d N C (j, (0 : ZMod d)) +
          (D x - D y) = 0 := by
        have hji : j ≠ i := Ne.symm ne
        dsimp [spread, C]
        simp only [↓reduceIte, hji]
        ring
      have hsep := (h C hc).sep (i := (i, (0 : ZMod d))) (j := (j, (0 : ZMod d)))
        (x := x) (y := y) (by rw [hzero]; exact dvd_zero _)
      exact ne (congrArg Prod.fst hsep.1)
    subst hij
    rw [sub_self, zero_add] at hd
    obtain ⟨q, hq⟩ := hd
    let v₁ : ZMod d := 0
    let v₂ : ZMod d := (q : ZMod d)
    have hd_q : (d : ℤ) ∣ (v₁.cast : ℤ) - (v₂.cast : ℤ) + q := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [v₁, v₂]
    have hdN_dvd : ((d * N : ℕ) : ℤ) ∣
        spread d N B (i, v₁) - spread d N B (i, v₂) + (D x - D y) := by
      have heq_expr : spread d N B (i, v₁) - spread d N B (i, v₂) + (D x - D y) =
          (N : ℤ) * ((v₁.cast : ℤ) - (v₂.cast : ℤ) + q) := by
        dsimp [spread]
        rw [hq]
        ring
      rw [heq_expr, show ((d * N : ℕ) : ℤ) = (N : ℤ) * (d : ℤ) by push_cast; ring]
      exact mul_dvd_mul_left (N : ℤ) hd_q
    exact ⟨rfl, ((h B (fun _ => rfl)).sep hdN_dvd).2⟩

theorem CommonSize.divisor {d k N : ℕ} [NeZero d]
    (h : CommonSize (d * k) (d * N)) : CommonSize k N := by
  intro I _ A hI
  have hId : Fintype.card (I × ZMod d) = d * k := by
    rw [Fintype.card_prod, ZMod.card, hI, mul_comm]
  obtain ⟨L, _, D, hD⟩ := h (expandA d A) hId
  refine ⟨L, inferInstance, D, ?_⟩
  intro J _ B hpair
  exact Complete.of_spread_lifts (d := d) B D fun C hc =>
    hD (spread d N C) (hpair.product_lift C hc)

theorem SharedSize.divisor {d k N : ℕ} [NeZero d] [NeZero N]
    (h : SharedSize (d * k) (d * N)) : SharedSize k N := by
  have : NeZero (d * N) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne N)⟩
  exact CommonSize.sharedSize (CommonSize.divisor (d := d) h.commonSize)

end PrescribedSizeDescent

section MainQuadraticTheorems

/-- Adjoining any power `p^n` of an odd prime `p` with `p.Coprime R` and `R < p^2`
preserves and reflects the prescribed-size common-complement property between odd size
`k₀` in `ZMod (2^a * R)` and size `p^n * k₀` in `ZMod (2^a * (p^n * R))` whenever
`(R + p)^2 < 4 * p^2 * k₀`, independently of the exponent `a` of `2`. The forward (`←`)
transfer uses `R < p^2` and `(R + p)^2 < 4 * p^2 * k₀`, while the reverse (`→`) descent
follows unconditionally from `SharedSize.divisor`. -/
theorem quadratic_extension_iff {p R k₀ : ℕ}
    (hp : p.Prime) (ho : 2 < p)
    (hR_odd : Odd R) (hR_cop : p.Coprime R) (hR_lt : R < p ^ 2)
    (hk₀_odd : Odd k₀) (hk₀_gt : (R + p) ^ 2 < 4 * p ^ 2 * k₀)
    (a n : ℕ) :
    SharedSize (p ^ n * k₀) (2 ^ a * (p ^ n * R)) ↔ SharedSize k₀ (2 ^ a * R) := by
  have hR_ne : R ≠ 0 := (Odd.pos hR_odd).ne'
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero (2 ^ a * R) := ⟨mul_ne_zero (pow_ne_zero a (by decide)) hR_ne⟩
  constructor
  · intro h
    rw [show 2 ^ a * (p ^ n * R) = p ^ n * (2 ^ a * R) by ring] at h
    exact h.divisor
  · intro h
    exact h.adjoin_quadratic hp ho hR_odd hR_cop hR_lt hk₀_odd hk₀_gt n

/-- Starting at odd cardinality `k₀` and odd order `R`, adjoin any finite sequence of
coprime odd prime powers `p^n` in the quadratic regime `S < p^2` and
`(S + p)^2 < 4 * p^2 * k`, scaling both the odd order and the spectral cardinality
by `p^n` at each step. -/
inductive QuadraticExtensions (k₀ R : ℕ) : ℕ → ℕ → Prop where
  | start : QuadraticExtensions k₀ R k₀ R
  | adjoin {k S p : ℕ} (e : QuadraticExtensions k₀ R k S)
      (hp : p.Prime) (ho : 2 < p) (hcop : p.Coprime S) (hlt : S < p ^ 2)
      (hgt : (S + p) ^ 2 < 4 * p ^ 2 * k) (n : ℕ) :
      QuadraticExtensions k₀ R (p ^ n * k) (p ^ n * S)

lemma QuadraticExtensions.odd_order {k₀ R k S : ℕ} (hR : Odd R)
    (e : QuadraticExtensions k₀ R k S) : Odd S := by
  induction e with
  | start => exact hR
  | adjoin _ hp ho _ _ _ _ ih => exact ((hp.odd_of_ne_two ho.ne').pow).mul ih

lemma QuadraticExtensions.odd_card {k₀ R k S : ℕ} (hk₀ : Odd k₀)
    (e : QuadraticExtensions k₀ R k S) : Odd k := by
  induction e with
  | start => exact hk₀
  | adjoin _ hp ho _ _ _ _ ih => exact ((hp.odd_of_ne_two ho.ne').pow).mul ih

theorem QuadraticExtensions.iff_sharedSize {k₀ R k S : ℕ}
    (hk₀ : Odd k₀) (hR : Odd R) (e : QuadraticExtensions k₀ R k S) (a : ℕ) :
    SharedSize k (2 ^ a * S) ↔ SharedSize k₀ (2 ^ a * R) := by
  induction e with
  | start => rfl
  | adjoin e' hp ho hcop hlt hgt n ih =>
      exact (quadratic_extension_iff hp ho (e'.odd_order hR) hcop hlt
        (e'.odd_card hk₀) hgt a n).trans ih

/-- Prescribed-size cyclic spectral-to-tiling and common-complement theorem for the odd
cardinality `k` produced by any sequence of large-prime extensions of `r * q^m` followed
by any sequence of quadratic-prime extensions (`S < p^2`, `(S + p)^2 < 4 * p^2 * k`),
uniformly for every power `2^a` in the group order. -/
theorem quadratic_spectral_to_tile {q r m R k₀ k S a : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqo : 2 < q) (hro : 2 < r) (hne : q ≠ r)
    (e_base : Extensions (r * q ^ m) R)
    (hk₀ : Odd k₀) (e_quad : QuadraticExtensions k₀ R k S)
    (T : Finset (ZMod (2 ^ a * S))) (hT : T.card = k) :
    ∃ D : Finset (ZMod (2 ^ a * S)), ∀ A, IsSpectralPair A T →
      Tiles A D ∧ A.card ∣ S := by
  have hd_base : Odd (r * q ^ m) :=
    (hr.odd_of_ne_two hro.ne').mul (hq.odd_of_ne_two hqo.ne').pow
  have hR_odd : Odd R := e_base.odd hd_base
  have hS_odd : Odd S := e_quad.odd_order hR_odd
  have hk_odd : Odd k := e_quad.odd_card hk₀
  have : NeZero (r * q ^ m) := ⟨(Odd.pos hd_base).ne'⟩
  have : NeZero (2 ^ a * (r * q ^ m)) :=
    ⟨mul_ne_zero (pow_ne_zero a (by decide)) (Odd.pos hd_base).ne'⟩
  have : NeZero (2 ^ a * S) :=
    ⟨mul_ne_zero (pow_ne_zero a (by decide)) (Odd.pos hS_odd).ne'⟩
  have hshared_R : Shared 2 (2 ^ a * R) :=
    (e_base.iff_shared hd_base a).mpr (Common.shared
      (Common.base Nat.prime_two hq hr hqo ((Nat.coprime_primes hq hr).mpr hne)
        (Nat.coprime_two_left.mpr hd_base)))
  have hk₀_not2 : ¬ 2 ∣ k₀ :=
    Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hk₀)
  have hshared_S : SharedSize k (2 ^ a * S) :=
    (e_quad.iff_sharedSize hk₀ hR_odd a).mpr (hshared_R.sharedSize hk₀_not2)
  obtain ⟨D, hD⟩ := hshared_S T hT
  refine ⟨D, ?_⟩
  intro A hA
  have ht : Tiles A D := hD A hA
  have hA_odd : Odd A.card := by rwa [hA.2.1, hT]
  have hc2 : (2 : ℕ).Coprime A.card := Nat.coprime_two_left.mpr hA_odd
  exact ⟨ht, (hc2.symm.pow_right a).dvd_of_dvd_mul_left ht.dvd⟩

/-- Over any `Shared 2 (2^a * R)` base with `R` odd (for instance any
`Extensions (r * q^m) R`), adjoining `p^n` with `p.Coprime R` and `R < p^2` gives a
common tiling complement and forces `p^n ∣ A.card` for every spectrum `T` of odd
cardinality satisfying `p^n * (R + p)^2 < 4 * p^2 * T.card`, without assuming
`p^n ∣ T.card` in advance. -/
theorem quadratic_step_spectral_to_tile {R p a n : ℕ}
    (hbase : Shared 2 (2 ^ a * R)) (hR_odd : Odd R)
    (hp : p.Prime) (hpo : 2 < p) (hcop : p.Coprime R) (hlt : R < p ^ 2)
    (T : Finset (ZMod (2 ^ a * (p ^ n * R))))
    (hT_odd : Odd T.card)
    (hT_gt : p ^ n * (R + p) ^ 2 < 4 * p ^ 2 * T.card) :
    ∃ D : Finset (ZMod (2 ^ a * (p ^ n * R))), ∀ A, IsSpectralPair A T →
      Tiles A D ∧ p ^ n ∣ A.card ∧ A.card ∣ p ^ n * R := by
  have : NeZero (2 ^ a * (p ^ n * R)) :=
    ⟨mul_ne_zero (pow_ne_zero a (by decide))
      (mul_ne_zero (pow_ne_zero n hp.ne_zero) (Odd.pos hR_odd).ne')⟩
  by_cases hdvd : p ^ n ∣ T.card
  · obtain ⟨k₀, hk₀_eq⟩ := hdvd
    have hk₀_odd : Odd k₀ := Odd.of_dvd_nat hT_odd ⟨p ^ n, by rw [hk₀_eq, mul_comm]⟩
    have hk₀_not2 : ¬ 2 ∣ k₀ :=
      Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hk₀_odd)
    have hk₀_gt : (R + p) ^ 2 < 4 * p ^ 2 * k₀ := by
      have h1 : p ^ n * (R + p) ^ 2 < p ^ n * (4 * p ^ 2 * k₀) := by
        calc
          p ^ n * (R + p) ^ 2 < 4 * p ^ 2 * T.card := hT_gt
          _ = 4 * p ^ 2 * (p ^ n * k₀) := by rw [hk₀_eq]
          _ = p ^ n * (4 * p ^ 2 * k₀) := by ring
      exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
    have hshared : SharedSize (p ^ n * k₀) (2 ^ a * (p ^ n * R)) :=
      (quadratic_extension_iff hp hpo hR_odd hcop hlt hk₀_odd hk₀_gt a n).mpr
        (hbase.sharedSize hk₀_not2)
    obtain ⟨D, hD⟩ := hshared T hk₀_eq
    refine ⟨D, fun A hA => ?_⟩
    have ht : Tiles A D := hD A hA
    have hA_odd : Odd A.card := by rwa [hA.2.1]
    have hc2 : (2 : ℕ).Coprime A.card := Nat.coprime_two_left.mpr hA_odd
    refine ⟨ht, ?_, (hc2.symm.pow_right a).dvd_of_dvd_mul_left ht.dvd⟩
    rw [hA.2.1, hk₀_eq]
    exact dvd_mul_right (p ^ n) k₀
  · refine ⟨∅, fun A hA => ?_⟩
    have hA_odd : Odd A.card := by rwa [hA.2.1]
    have hA_gt : p ^ n * (R + p) ^ 2 < 4 * p ^ 2 * A.card := by rwa [hA.2.1]
    have hpn_dvd := quadratic_pow_dvd_card hp hpo hR_odd hcop hlt hA hA_odd hA_gt
    rw [hA.2.1] at hpn_dvd
    exact False.elim (hdvd hpn_dvd)

lemma exists_isSpectralPair_of_eq_mul {N m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0)
    (hN : N = m * k) :
    ∃ S T : Finset (ZMod N), T.card = k ∧ IsSpectralPair S T := by
  subst hN
  have : NeZero k := ⟨hk⟩
  have hmk_ne : m * k ≠ 0 := mul_ne_zero hm hk
  have : NeZero (m * k) := ⟨hmk_ne⟩
  let A : ZMod k → ℤ := fun i => (m : ℤ) * (i.cast : ℤ)
  let B : ZMod k → ℤ := fun j => (j.cast : ℤ)
  have ha_sep : Sep (m * k) A := by
    intro i₁ i₂ hd
    dsimp [A] at hd
    rw [← mul_sub] at hd
    exact cast_sep k (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hm) hd)
  have hb_sep : Sep (m * k) B := by
    intro j₁ j₂ hd
    dsimp [B] at hd
    exact cast_sep k (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left k m)) hd)
  have hpair : Pair ℂ (m * k) A B := by
    refine ⟨by exact_mod_cast hmk_ne, ?_, rfl, ?_⟩
    · rw [ZMod.card]; exact_mod_cast hk
    · intro z hz i₁ i₂ hi
      let δ : ℤ := (i₁.cast : ℤ) - i₂.cast
      have hζk : IsPrimitiveRoot (z ^ m) k := hz.pow (Nat.pos_of_ne_zero hmk_ne) rfl
      have hζk_ne : z ^ m ≠ 0 := hζk.ne_zero hk
      have hndvd : ¬ (k : ℤ) ∣ δ := fun hd => hi (cast_sep k hd)
      have hζδ : (z ^ m) ^ δ ≠ 1 := fun h1 => hndvd ((root_eq hζk δ).mp h1)
      have hrewrite : (∑ j : ZMod k, z ^ ((A i₁ - A i₂) * B j)) =
          ∑ j : ZMod k, (z ^ m) ^ (δ * (j.cast : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [A, B, δ]
        rw [← zpow_natCast z m, ← zpow_mul]
        congr 1
        ring
      rw [hrewrite]
      let S_sum := ∑ j : ZMod k, (z ^ m) ^ (δ * (j.cast : ℤ))
      change S_sum = 0
      have hshift : S_sum = (z ^ m) ^ δ * S_sum := by
        calc
          S_sum = ∑ j : ZMod k, (z ^ m) ^ (δ * (((j + 1 : ZMod k).cast : ℤ))) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod k))
              (fun j : ZMod k => (z ^ m) ^ (δ * (j.cast : ℤ)))).symm
          _ = ∑ j : ZMod k, (z ^ m) ^ δ * (z ^ m) ^ (δ * (j.cast : ℤ)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← zpow_add₀ hζk_ne]
            apply phase_eq hζk hk
            have hj1 : (k : ℤ) ∣ (((j + 1 : ZMod k).cast : ℤ) - ((j.cast : ℤ) + 1)) := by
              rw [same_iff]; push_cast; simp
            convert dvd_mul_of_dvd_right hj1 δ using 1
            ring
          _ = (z ^ m) ^ δ * S_sum := by rw [← Finset.mul_sum]
      have hmul0 : ((z ^ m) ^ δ - 1) * S_sum = 0 := by linear_combination -hshift
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζδ)
  refine ⟨residues (m * k) A, residues (m * k) B, ?_, hpair.cyclic ha_sep hb_sep⟩
  rw [hb_sep.count, ZMod.card]

/-- Prescribed-size instance in `ZMod (2^a * (73^n * 405))` (`405 = 5 * 3^4`,
`73 < 405 < 73^2 = 5329`): spectral pairs of size `73^n * 45` exist for all `a, n`,
and every spectrum of cardinality `73^n * k₀` with odd `k₀ ≥ 11` admits a common
tiling complement for all its spectral partners (in particular `k₀ = 45 = 3^2 * 5`,
which for `n ≥ 2` and `a ≥ 7` separates this regime from prior transfer results). -/
theorem quadratic_example_73_405 (a n : ℕ) :
    (∃ S T : Finset (ZMod (2 ^ a * (73 ^ n * 405))),
      T.card = 73 ^ n * 45 ∧ IsSpectralPair S T) ∧
    ∀ {k₀ : ℕ}, Odd k₀ → 11 ≤ k₀ →
      ∀ (T : Finset (ZMod (2 ^ a * (73 ^ n * 405)))), T.card = 73 ^ n * k₀ →
        ∃ D : Finset (ZMod (2 ^ a * (73 ^ n * 405))), ∀ A, IsSpectralPair A T →
          Tiles A D ∧ A.card ∣ 73 ^ n * 405 := by
  refine ⟨exists_isSpectralPair_of_eq_mul (m := 2 ^ a * 9) (k := 73 ^ n * 45)
      (mul_ne_zero (pow_ne_zero a (by decide)) (by decide))
      (mul_ne_zero (pow_ne_zero n (by decide)) (by decide))
      (by ring), ?_⟩
  intro k₀ hk₀_odd hk₀_ge T hT
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h73 : Nat.Prime 73 := by decide
  have hcop73 : (73 : ℕ).Coprime (5 * 3 ^ 4) := by decide
  have hlt73 : 5 * 3 ^ 4 < 73 ^ 2 := by decide
  have hgt73 : (5 * 3 ^ 4 + 73) ^ 2 < 4 * 73 ^ 2 * k₀ := by omega
  have e_quad : QuadraticExtensions k₀ (5 * 3 ^ 4) (73 ^ n * k₀) (73 ^ n * (5 * 3 ^ 4)) :=
    QuadraticExtensions.start.adjoin h73 (by decide) hcop73 hlt73 hgt73 n
  exact quadratic_spectral_to_tile h3 h5 (by decide) (by decide) (by decide)
    Extensions.start hk₀_odd e_quad T hT

end MainQuadraticTheorems

end TruthMines.OddFuglede
