module

public import TruthMines.Results.BicyclicDominance.PlaneAction

/-!
# Detection of the constant vectors annihilated by p and both differences
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

open Matrix PowerSeries

def constantPack : Vectors p s →+ FirstSquare p s where
  toFun v := pack (fun _ ↦ p • v)
  map_zero' := by rw [smul_zero]; exact map_zero _
  map_add' v w := by
    rw [smul_add]
    exact map_add pack (fun _ ↦ p • v) (fun _ ↦ p • w)

theorem constantPack_mat (Z : Mat p s) (v : Vectors p s) :
    blocks 1 1 2 Z (constantPack v) = constantPack (Z *ᵥ v) := by
  simp only [constantPack, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pack_mat, mulVec_smul]

private theorem norm_relation :
    Y p s * (∑ j : ZMod p, (1 + Y p s)^j.val) = omegaAt 1 (Y p s) := by
  have h : (∑ j : ZMod p, (1 + Y p s)^j.val) = ∑ n ∈ range p, (1 + Y p s)^n := by
    apply sum_bij (fun j _ ↦ j.val)
    · exact fun j _ ↦ mem_range.mpr j.val_lt
    · exact fun _ _ _ _ he ↦ ZMod.val_injective _ he
    · intro n hn
      exact ⟨↑n, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩
    · intros; rfl
  rw [h, omegaAt, pow_one]
  simpa only [add_sub_cancel_left] using mul_geom_sum (1 + Y p s) p

private theorem divide {v : Vectors p s}
    (h : p • v ∈ shortRelations p s 1 2) :
    ∃ q r : Vectors p s, v = omegaAt 1 (Y p s) *ᵥ q + (p : Mat p s) *ᵥ r := by
  obtain ⟨x,hx,y,hy,hxy⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨r,rfl⟩ := mem_image.mp hy
  have he : (p : Mat p s) *ᵥ (v - (p : Mat p s) *ᵥ r) = x := by
    rw [mulVec_sub, mulVec_mulVec, ← pow_two, natCast_mulVec,
      Nat.cast_smul_eq_nsmul, ← hxy, add_sub_cancel_right]
  obtain ⟨q,hq⟩ := mem_image.mp ((regular_at 1).sat _ (he.symm ▸ hx :
    (p : Mat p s) *ᵥ (v - (p : Mat p s) *ᵥ r) ∈ imageOf (omegaAt 1 (Y p s))))
  exact ⟨q, r, by rw [hq, sub_add_cancel]⟩

private theorem residue_of_omega (v w : Vectors p s)
    (h : omegaAt 1 (Y p s) *ᵥ v = (p : Mat p s) *ᵥ w) : red v = 0 := by
  obtain ⟨W,hW⟩ := omega_shape (p := p) (s := s) 1
  rw [hW, pow_one, add_mulVec, mul_Y_pow, ← mulVec_mulVec] at h
  funext i
  have he := congrArg PadicInt.toZMod
    (congrArg (coeff (0+p)) (congrFun h i))
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, coeff_X_pow_mul,
    mat_p, coeff_p, mat_p, coeff_p, map_add, map_mul, map_mul, map_natCast,
    ZMod.natCast_self, zero_mul, zero_mul, add_zero, coeff_zero_eq_constantCoeff] at he
  exact he

theorem constantPack_detect (v : Vectors p s) (hv : constantPack v = 0) : red v = 0 := by
  let M := ∑ j : ZMod p, (1 + Y p s)^j.val
  have h : p • (M *ᵥ v) ∈ shortRelations p s 1 2 := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' _ (p • (M *ᵥ v)) = _
    have he := congrFun hv 0
    simp only [constantPack, pack, AddMonoidHom.coe_mk, ZeroHom.coe_mk, act_mk,
      mulVec_smul, ← map_sum, ← Finset.smul_sum, ← sum_mulVec] at he
    exact he
  obtain ⟨q,r,hr⟩ := divide h
  have hY : red (Y p s *ᵥ q) = 0 := by
    rw [red_mat, residue_Y, zero_mulVec]
  have hh : omegaAt 1 (Y p s) *ᵥ (v - Y p s *ᵥ q) =
      (p : Mat p s) *ᵥ (Y p s *ᵥ r) := by
    rw [mulVec_sub, ← norm_relation, ← mulVec_mulVec, hr, mulVec_add, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, show Y p s * M = omegaAt 1 (Y p s) from norm_relation,
      (central_Y 1 (Y p s)).eq, ← Nat.cast_comm, add_sub_cancel_left, mulVec_mulVec]
  have he := residue_of_omega _ _ hh
  rwa [map_sub, hY, sub_zero] at he


/-- Keep only the constant coefficient before inserting the lifted values
into the group ring. -/
def flattenVec : Vectors p s →+ Vectors p s where
  toFun v i := C (constantCoeff (v i))
  map_zero' := by funext i; simp
  map_add' _ _ := by funext i; simp

def layer : (Plane p → Vectors p s) →+ FirstSquare p s where
  toFun f := pack (fun x ↦ p • flattenVec (f x))
  map_zero' := by simp only [Pi.zero_apply, map_zero, smul_zero]; exact map_zero _
  map_add' f g := by
    simp only [Pi.add_apply, map_add, smul_add]
    exact map_add pack (fun x ↦ p • flattenVec (f x)) (fun x ↦ p • flattenVec (g x))

private theorem flattenVec_div {v : Vectors p s} (hv : red v = 0) : ∃ w : Vectors p s, flattenVec v = p • w := by
  have hd (i : Fin s) : (p : ℤ_[p]) ∣ constantCoeff (v i) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact congrFun hv i
  choose w hw using hd
  refine ⟨fun i ↦ C (w i), ?_⟩
  funext i
  change C (constantCoeff (v i)) = p • C (w i)
  rw [hw, map_mul, map_natCast, nsmul_eq_mul]

theorem kill_pp (u : FirstSquare p s) : p • p • u = 0 := by
  have h : blocks 1 1 2 ((p : Mat p s)^2) = 0 := by
    rw [← map_zero (blocks 1 1 2)]
    apply blocks_eq
    rw [killed_p, map_zero]
  rw [← AddMonoid.End.natCast_apply, ← AddMonoid.End.natCast_apply, ← end_mul, ← pow_two,
    ← map_natCast (blocks 1 1 2), ← map_pow, h]
  rfl

theorem layer_zero {f : Plane p → Vectors p s} (hf : ∀ x, red (f x) = 0) : layer f = 0 := by
  choose g hg using fun x ↦ flattenVec_div (hf x)
  have he : layer f = pack (p • p • g) := by
    change pack (fun x ↦ p • flattenVec (f x)) = _
    congr 1
    funext x
    rw [hg, Pi.smul_apply, Pi.smul_apply]
  rw [he, map_nsmul, map_nsmul, kill_pp]

theorem layer_eq {f g : Plane p → Vectors p s} (h : ∀ x, red (f x) = red (g x)) :
    layer f = layer g := by
  rw [← sub_eq_zero, ← map_sub]
  apply layer_zero
  intro x
  rw [Pi.sub_apply, map_sub, h x, sub_self]

theorem layer_const (v : Vectors p s) : layer (fun _ ↦ v) = constantPack v := by
  have hex (i : Fin s) : X ∣ v i - flattenVec v i := by
    rw [X_dvd_iff, map_sub]
    exact sub_eq_zero.mpr (constantCoeff_C _).symm
  choose w hw using hex
  have he : v - flattenVec v = Y p s *ᵥ w := by
    rw [← pow_one (Y p s), mul_Y_pow, pow_one]
    exact funext hw
  change constantPack (flattenVec v) = constantPack v
  symm
  rw [← sub_eq_zero, ← map_sub, he, ← constantPack_mat]
  have hz := shift_pack (0,1) (fun _ ↦ p • w)
  rw [shift_y, end_add, end_one, add_eq_left] at hz
  exact hz

theorem constantPack_zero {v : Vectors p s} (h : red v = 0) : constantPack v = 0 := by
  rw [← layer_const]
  exact layer_zero fun _ ↦ h

end TruthMines.Results.BicyclicDominance
