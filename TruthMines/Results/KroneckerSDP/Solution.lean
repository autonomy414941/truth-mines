module

public import TruthMines.Results.KroneckerSDP.Statement
import TruthMines.Results.KroneckerSDP.Sound

/-!
# Solutions for `TruthMines.Results.KroneckerSDP`
-/

namespace TruthMines.Results.KroneckerSDP

public theorem kronecker_dot_eq : Claim.kronecker_dot_eq :=
  fun {_ _ _} hdim hradix lhs rhs hlhs hrhs =>
    SoundImpl.kronecker_dot_eq hdim hradix lhs rhs hlhs hrhs

public theorem unpackRow_spec : Claim.unpackRow_spec :=
  fun {_} hspec compact len hlen =>
    SoundImpl.unpackRow_spec hspec compact len hlen

public theorem signed_dot_from_biased : Claim.signed_dot_from_biased :=
  fun {_} bias x y a b hx hy =>
    SoundImpl.signed_dot_from_biased bias x y a b hx hy

public theorem kdotBiased_eq : Claim.kdotBiased_eq :=
  fun {_} hspec cl ll cr lr hl hr =>
    SoundImpl.kdotBiased_eq hspec cl ll cr lr hl hr

public theorem kdotSignedParts_eq : Claim.kdotSignedParts_eq :=
  fun {_} hspec cl ll cr lr hl hr =>
    SoundImpl.kdotSignedParts_eq hspec cl ll cr lr hl hr

public theorem kdotSigned_eq : Claim.kdotSigned_eq :=
  fun {_} hspec cl ll cr lr hl hr =>
    SoundImpl.kdotSigned_eq hspec cl ll cr lr hl hr

public theorem weighted_gram_quadForm_eq.{u_1} : Claim.weighted_gram_quadForm_eq.{u_1} :=
  fun {_ _ _ _} L w x =>
    SoundImpl.weighted_gram_quadForm_eq L w x

public theorem gram_quadForm_eq.{u_1} : Claim.gram_quadForm_eq.{u_1} :=
  fun {_ _ _ _} L x =>
    SoundImpl.gram_quadForm_eq L x

public theorem weighted_gram_quadForm_nonneg.{u_1} : Claim.weighted_gram_quadForm_nonneg.{u_1} :=
  fun {_ _ _ _ _ _} L w x =>
    SoundImpl.weighted_gram_quadForm_nonneg L w x

public theorem gram_quadForm_nonneg.{u_1} : Claim.gram_quadForm_nonneg.{u_1} :=
  fun {_ _ _ _ _ _} L x =>
    SoundImpl.gram_quadForm_nonneg L x

public theorem block_gram_quadForm_nonneg.{u_1} : Claim.block_gram_quadForm_nonneg.{u_1} :=
  fun {_ _ _ _ _ _ _} L x =>
    SoundImpl.block_gram_quadForm_nonneg L x

public theorem copositive_of_gram_le.{u_1} : Claim.copositive_of_gram_le.{u_1} :=
  fun {_ _ _ _ _ _} L M hle x hx =>
    SoundImpl.copositive_of_gram_le L M hle x hx

public theorem checkRowVs_sound : Claim.checkRowVs_sound :=
  fun {_} pred row rows hchk =>
    SoundImpl.checkRowVs_sound pred row rows hchk

public theorem checkUpperRange_sound_offset : Claim.checkUpperRange_sound_offset :=
  fun {_} idxOf pred lo hi offset rows hidx hchk {_ _} ha_lo ha_hi hab hb =>
    SoundImpl.checkUpperRange_sound_offset idxOf pred lo hi offset rows hidx hchk ha_lo ha_hi hab hb

public theorem checkUpperRange_sound : Claim.checkUpperRange_sound :=
  fun {_} idxOf pred lo hi rows hidx hchk {_ _} ha_lo ha_hi hab hb =>
    SoundImpl.checkUpperRange_sound idxOf pred lo hi rows hidx hchk ha_lo ha_hi hab hb

public theorem checkListRange_sound : Claim.checkListRange_sound :=
  fun {_} pred lo hi items hchk {_} hlo hhi hlt =>
    SoundImpl.checkListRange_sound pred lo hi items hchk hlo hhi hlt

end TruthMines.Results.KroneckerSDP
