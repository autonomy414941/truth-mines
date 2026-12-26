module

public import TruthMines.Results.SidonDistinctDistanceConstant.CertificateChecker
public import TruthMines.Results.SidonDistinctDistanceConstant.UpperBoundCertPart1
public import TruthMines.Results.SidonDistinctDistanceConstant.UpperBoundCertPart2
public import TruthMines.Results.SidonDistinctDistanceConstant.UpperBoundCertPart5

/-!
# Root Upper-Bound Bitmask Certificate (`DDC < 273 / 125 = 2.184`)

Assembles the `17265`-node (`8633`-leaf) Mathlib-free bitmask witness certificate tree
`sidonUpperCertTree` from `UpperBoundCertPart1`–`UpperBoundCertPart5` and verifies it in pure
kernel for `sidonUpperTargetScaled = 2183999000000`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace TruthMines.Results.SidonDistinctDistanceConstant

def sidonUpperCertTree : MaskTree :=
  (.br 1 (.br 2 (.br 4 certSubtree21 (.br 5 (.br 7 (.br 14 (.br 22 .lf .lf) (.br 15 (.br 22 .lf .lf) (.br 16 .lf .lf))) (.br 10 (.br 12 .lf .lf) (.br 11 (.br 13 .lf .lf) .lf))) (.br 6 (.br 8 .lf .lf) .lf))) .lf) .lf)

theorem sidonUpperCertTree_valid :
    verifyMaskTree sidonUpperTargetScaled sidonLindstromTable sidonUpperCertTree
      [] 0 0 0 0 1 sidonLindstromTable sidonTailTable = true := by
  unfold sidonUpperCertTree
  change verifyMaskTree sidonUpperTargetScaled sidonLindstromTable _ [] 0 0 0 0 1
    [1, 2, 4, 7, 11, 17, 24, 32, 42, 53, 66, 81, 97, 114, 133, 154, 176, 200, 226, 253, 282, 313, 345, 379, 414, 451, 490, 531, 574, 618, 664, 712, 761, 812, 865, 919, 975, 1033, 1093, 1155, 1219, 1284, 1351, 1420, 1490, 1562, 1636, 1712, 1789, 1868, 1949, 2032, 2117, 2204, 2293, 2383, 2475, 2569, 2664, 2761, 2860, 2961, 3064, 3168, 3274, 3382, 3492, 3604, 3718, 3834, 3951, 4071, 4192, 4314, 4439, 4565, 4693, 4823, 4955, 5088, 5224, 5361, 5500, 5641, 5784, 5929, 6076, 6225, 6375, 6527]
    [2304199583602, 1304199583602, 804199583602, 554199583602, 411342440744, 320433349834, 261609820422, 219943153755, 188693153755, 164883629945, 146015705416, 130864190264, 118518511251, 108209232900, 99437303075, 91918506082, 85424999588, 79743181406, 74743181406, 70318402644, 66365833474, 62819734183, 59624846004, 56726295279, 54087772851, 51672313913, 49455019012, 47414202685, 45530963513, 43788803234, 42170680256, 40664656159, 39260161776, 37946101329, 36714574235, 35558504870, 34470365588, 33444724562, 32476670350, 31561757266, 30695956400, 29875611855, 29096795655, 28356603204, 27652377851, 26981236911, 26341032045, 25729785101, 25145672951, 24586701458, 24051369552, 23538285919, 23046159934, 22573793377, 22120072868, 21683962968, 21264323857, 20860283452, 20471026931, 20095651555, 19733463941, 19383813591, 19046089849, 18719719091, 18404062525, 18098625750, 17802942722, 17516573878, 17239104399, 16970142591, 16709318386, 16456217905, 16210578013, 15972028394, 15740224963, 15514948999, 15295890948, 15082807632, 14875467802, 14673651454, 14477110573, 14285686376, 14099154012, 13917335830, 13740062296, 13567171562, 13398509055, 13233927093, 13073284522, 12916421776, 12763212031] = true
  refine verifyMaskTree_br_step (nextUsed := 0) (nextConflict := 0) (nextSum := 1000000000000) rfl rfl rfl rfl ?_ ?_
  ·
    refine verifyMaskTree_br_step (nextUsed := 0x2) (nextConflict := 0xc) (nextSum := 1500000000000) rfl rfl rfl rfl ?_ ?_
    ·
      refine verifyMaskTree_br_step (nextUsed := 0xe) (nextConflict := 0xfc) (nextSum := 1750000000000) rfl rfl rfl rfl ?_ ?_
      ·
        exact certSubtree21_valid
      ·
        rfl
    ·
      rfl
  ·
    rfl

end TruthMines.Results.SidonDistinctDistanceConstant
