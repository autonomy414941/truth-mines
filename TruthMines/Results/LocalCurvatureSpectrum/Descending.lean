module

public import TruthMines.Results.LocalCurvatureSpectrum.CurvatureRate

@[expose] public noncomputable section

namespace TruthMines.Results.LocalCurvatureSpectrum

open TruthMines.Core.RingTheory.LocalHomological CategoryTheory Filter Finset
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open scoped Topology

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- High-degree lengths vanish on all actual free syzygy resolutions
of the specified finite module. -/
def vanishesOn (F : LengthTheory R) (e : ℕ) (X : FiniteMod R) : Prop :=
  ∀ (n : ℕ) (i : ℤ), (e:ℤ) < i → F.value i (syzygyComplex X n)=0

namespace RatedModule

variable (M N : RatedModule R)

def average (F : LengthTheory R) : LengthTheory R :=
  averagedTheory M.X M.positive M.rate_pos M.upper M.mean F

/-- Vanishing on the module being averaged implies vanishing of the
averaged unit, by the actual tensor unit isomorphism. -/
theorem average_vanish_unit (F : LengthTheory R) (e : ℕ)
    (hM : vanishesOn F e M.X) :
    vanishes (M.average F) e := by
  intro i hi
  change averageValue M.X M.mean F i (unitCpx R)=0
  rw [average_unit]
  have he : (fun n => F.value i (syzygyComplex M.X n))=0 := by
    funext n
    exact hM n i hi
  rw [he,bettiMean_zero]

/-- Exact geometric recurrence at a module on which the pre-average
length theory vanishes. Both adjacent cover inequalities have zero
error. There is no exchange of infinite averages. -/
theorem profile_geometric (F : LengthTheory R) (e : ℕ)
    (hN : vanishesOn F e N.X) (V : vanishes (M.average F) e) (n : ℕ) :
    syzProfile N.X (M.average F) e (n+1) =
      M.r*syzProfile N.X (M.average F) e n := by
  let W := syzygyComplex N.X n
  let f := averagingProfile M.X F ((e:ℤ)+1) W
  let g := averagingProfile M.X F ((e:ℤ)+1+1) W
  have hf : Controlled (envelope (bettiSeq M.X) M.r) f :=
    averagingProfile_controlled M.X M.positive M.rate_pos M.upper M.mean F _ _
  have he : g=fun j => f (j+1) := by
    funext j
    have h := F.coverBounds (M.X.syzygy j) W ((e:ℤ)+1+1)
    have hz₁ : F.value ((e:ℤ)+1+1) W=0 := hN n _ (by omega)
    have hz₂ : F.value ((e:ℤ)+1) W=0 := hN n _ (by omega)
    rw [show (e:ℤ)+1+1-1=(e:ℤ)+1 by omega,hz₁,hz₂,mul_zero,
      zero_add,add_zero] at h
    exact le_antisymm h.1 h.2
  change (M.average F).value ((e:ℤ)+1) (syzygyComplex N.X (n+1)) = _
  rw [← dimension_shift N.X (M.average F) e V n ((e:ℤ)+1) (by omega)]
  change bettiMean M.mean g=M.r*bettiMean M.mean f
  rw [he,(bettiMean_translate M.positive M.rate_pos M.upper M.mean hf 1).2,pow_one]

/-- When the right-hand module has genuinely smaller curvature,
the finite term filtration bounds its error at a strictly smaller
rate than the exact recurrence. This forces that error to vanish. -/
theorem smaller_vanishesOn (F : LengthTheory R) (e : ℕ)
    (hN : vanishesOn F e N.X) (V : vanishes (M.average F) e)
    (hlt : N.r < M.r) :
    vanishesOn (M.average F) e N.X := by
  let F' := M.average F
  let f := syzProfile N.X F' e
  have hf_pos (n : ℕ) : 0 ≤ f n := F'.nonneg _ _
  have hgeo (n : ℕ) : f (n+1)=M.r*f n := M.profile_geometric N F e hN V n
  have hpow (n : ℕ) : f n=M.r^n*f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [hgeo,ih,pow_succ]; ring
  let τ := (N.r+M.r)/2
  let γ := τ/N.r
  have hτ : 0 < τ := by dsimp [τ]; linarith [N.rate_pos,M.rate_pos]
  have hτN : N.r < τ := by dsimp [τ]; linarith
  have hτM : τ < M.r := by dsimp [τ]; linarith
  have hγ : 1 < γ := (lt_div_iff₀ N.rate_pos).2 (by simpa using hτN)
  obtain ⟨C,hC,hC'⟩ := N.upper γ hγ
  have hτeq : N.r*γ=τ := by dsimp [γ]; field_simp [N.rate_pos.ne']
  have hB (n : ℕ) : (N.X.rank n:ℝ) ≤ C*τ^n := by
    have h := (div_le_iff₀ (pow_pos N.rate_pos n)).mp (hC' n)
    exact h.trans_eq (by rw [← hτeq,mul_pow]; ring)
  let B := C*(∑ j∈range (e+2), τ^j*F'.value (((e+1:ℕ):ℤ)-j) (unitCpx R))
  have hbound (n : ℕ) : f n ≤ B*τ^n := by
    have h := F'.tensorBound (N.X.syzygy n).freeCpx (unitCpx R) (e+1)
    rw [LengthTheory.tensorUnit_value] at h
    change F'.value ((e+1:ℕ):ℤ) (syzygyComplex N.X n) ≤ _ at h
    have h' : f n ≤ ∑ j∈range (e+2), (N.X.rank (n+j):ℝ)*
        F'.value (((e+1:ℕ):ℤ)-j) (unitCpx R) := by
      have he : ((e+1:ℕ):ℤ)=(e:ℤ)+1 := by omega
      rw [he] at h
      simpa only [f,syzProfile,N.X.freeCpx_rank_syzygy,Nat.cast_add,Nat.cast_one,show e+1+1=e+2 by omega] using h
    apply h'.trans
    calc
      _ ≤ ∑ j∈range (e+2), (C*τ^(n+j))*F'.value (((e+1:ℕ):ℤ)-j) (unitCpx R) := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hB (n+j)) (F'.nonneg _ _)
      _ = B*τ^n := by
        dsimp [B]
        rw [Finset.mul_sum,Finset.sum_mul]
        apply sum_congr rfl
        intro j _
        rw [pow_add]
        ring
  have hle (n : ℕ) : f 0≤B*(τ/M.r)^n := by
    calc
      f 0 = f n/M.r^n := by rw [hpow n]; field_simp [pow_ne_zero n M.rate_pos.ne']
      _ ≤ (B*τ^n)/M.r^n := div_le_div_of_nonneg_right (hbound n) (pow_nonneg M.rate_pos.le _)
      _ = _ := by rw [div_pow τ M.r n,mul_div_assoc]
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hτ.le M.rate_pos.le) ((div_lt_one M.rate_pos).2 hτM)).const_mul B
  have hz : f 0≤0 := by
    have h := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
    simpa only [mul_zero] using h
  have hf0 : f 0=0 := le_antisymm hz (hf_pos 0)
  have hfzero (n : ℕ) : f n=0 := by rw [hpow,hf0,mul_zero]
  intro n i hi
  let k := (i-e-1).toNat
  have hk : i=(e:ℤ)+1+k := by dsimp [k]; omega
  rw [hk,dimension_shift_k N.X F' e V n k]
  exact hfzero (n+k)

end RatedModule

namespace MaximalGenerators

variable (G : MaximalGenerators R)

/-- Apply the means in decreasing order of curvature. A list in
increasing order therefore naturally recurses from its tail. -/
def rateTheory : List (RatedModule R) → LengthTheory R
  | [] => G.baseTheory
  | M::ms => M.average (rateTheory ms)

theorem base_vanishesOn (X : FiniteMod R) : vanishesOn G.baseTheory G.e X := by
  intro n i hi
  rw [G.baseTheory.quasiIso _ _ (X.syzygy n).pointCpx (X.syzygy n).augmentation]
  exact G.baseSingle_vanish _ _ hi

/-- Every initial segment of a strictly decreasing rate sequence
preserves high-degree vanishing on the unit and every module of
curvature strictly below all the rates already used. -/
theorem rateTheory_vanish (ms : List (RatedModule R))
    (hs : ms.Pairwise (fun M N => M.r < N.r)) :
    vanishes (rateTheory G ms) G.e ∧
      ∀ N : RatedModule R, (∀ M∈ms, N.r < M.r) →
        vanishesOn (rateTheory G ms) G.e N.X := by
  induction ms with
  | nil =>
    exact ⟨fun i hi => G.baseSingle_vanish _ _ hi,fun N _ => base_vanishesOn G N.X⟩
  | cons M ms ih =>
    have hpair := List.pairwise_cons.mp hs
    obtain ⟨hV,hSmall⟩ := ih hpair.2
    have hM := hSmall M hpair.1
    have V := M.average_vanish_unit (rateTheory G ms) G.e hM
    refine ⟨V,fun N hN => ?_⟩
    have h' := hSmall N (fun P hP => hN P (List.mem_cons_of_mem _ hP))
    exact M.smaller_vanishesOn N (rateTheory G ms) G.e h' V
      (hN M List.mem_cons_self)

end MaximalGenerators

end TruthMines.Results.LocalCurvatureSpectrum
