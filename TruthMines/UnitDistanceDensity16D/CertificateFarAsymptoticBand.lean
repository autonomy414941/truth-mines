import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
far-asymptotic envelope region `[15720970 / 16384, 21233664 / 16384]` (`655` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certFarAsymptoticBandStart : Nat := 15720970

def certFarAsymptoticBandEnd : Nat := 21233664

private def certFarAsymptoticBandEntrySteps : List Nat := [
  2839, 2592, 2503, 2504, 2586, 2828, 3209, 3703, 4251, 4746, 5002, 4658, 4144, 3604, 3134, 2785,
  2582, 2546, 2547, 2684, 2976, 3403, 3928, 4473, 4913, 4925, 4496, 3955, 3431, 3004, 2713, 2579,
  2579, 2622, 2832, 3192, 3673, 4222, 4737, 5067, 4752, 4243, 3697, 3217, 2859, 2651, 2615, 2616,
  2759, 3061, 3500, 4035, 4580, 5000, 4925, 4467, 3918, 3403, 2996, 2735, 2641, 2641, 2730, 2987,
  3392, 3907, 4462, 4933, 5033, 4622, 4079, 3546, 3108, 2811, 2679, 2680, 2733, 2961, 3344, 3846,
  4404
]

private def certFarAsymptoticBandInitialSteps : List Nat := [
  4900, 5094, 4711, 4176, 3633, 3180, 2866, 2717, 2718, 2757, 2975, 3351, 3851, 4411, 4912, 5123,
  4743, 4206, 3661, 3207, 2894, 2749, 2750, 2796, 3023, 3410, 3918, 4480, 4971, 5123, 4720, 4174,
  3634, 3192, 2898, 2778, 2778, 2853, 3108, 3519, 4046, 4608, 5069, 5086, 4638, 4081, 3554, 3141,
  2885, 2811, 2812, 2936, 3237, 3688, 4237, 4788, 5186, 4992, 4490, 3929, 3431, 3065, 2870, 2868,
  2870, 3065, 3432, 3932, 4500, 5010, 5214, 4819, 4269, 3722, 3276, 2984, 2878, 2879, 2976, 3258,
  3699, 4247
]

private def certFarAsymptoticBandLowerSteps : List Nat := [
  4807, 5222, 5059, 4557, 3992, 3489, 3123, 2933, 2933, 2945, 3156, 3540, 4058, 4630, 5122, 5215,
  4778, 4215, 3677, 3259, 3006, 2950, 2952, 3104, 3441, 3926, 4496, 5029, 5310, 4934, 4385, 3828,
  3374, 3079, 2978, 2978, 3088, 3392, 3855, 4419, 4971, 5344, 5036, 4499, 3933, 3459, 3139, 3012,
  3012, 3100, 3387, 3838, 4399, 4960, 5352, 5089, 4557, 3988, 3505, 3178, 3045, 3046, 3130, 3417,
  3871, 4434, 4996, 5383, 5097, 4560, 3989, 3512, 3195, 3077, 3077, 3180, 3485, 3955, 4526, 5079,
  5423, 5058
]

private def certFarAsymptoticBandLowerMidSteps : List Nat := [
  4505, 3940, 3482, 3193, 3111, 3111, 3254, 3595, 4093, 4675, 5204, 5395, 4970, 4398, 3848, 3425,
  3183, 3158, 3161, 3361, 3753, 4288, 4872, 5351, 5314, 4820, 4239, 3720, 3352, 3181, 3181, 3240,
  3516, 3969, 4539, 5107, 5491, 5162, 4607, 4035, 3571, 3283, 3211, 3212, 3374, 3739, 4261, 4850,
  5357, 5404, 4925, 4340, 3809, 3428, 3248, 3248, 3304, 3582, 4042, 4619, 5186, 5547, 5171, 4605,
  4035, 3585, 3322, 3285, 3288, 3490, 3892, 4441, 5031, 5492, 5352, 4824, 4236, 3737, 3411, 3303,
  3304, 3440
]

private def certFarAsymptoticBandCentralSteps : List Nat := [
  3791, 4309, 4905, 5421, 5478, 4993, 4402, 3871, 3498, 3338, 3338, 3424, 3736, 4228, 4821, 5368,
  5558, 5111, 4522, 3971, 3570, 3377, 3377, 3432, 3720, 4197, 4786, 5348, 5607, 5180, 4593, 4033,
  3619, 3413, 3412, 3456, 3738, 4212, 4802, 5367, 5632, 5204, 4615, 4055, 3643, 3441, 3441, 3494,
  3785, 4270, 4865, 5424, 5636, 5186, 4592, 4039, 3643, 3465, 3466, 3547, 3865, 4371, 4973, 5513,
  5612, 5125, 4525, 3989, 3626, 3491, 3492, 3621, 3981, 4517, 5124, 5624, 5550, 5017, 4416, 3912,
  3600, 3530
]

private def certFarAsymptoticBandUpperMidSteps : List Nat := [
  3532, 3727, 4144, 4716, 5316, 5745, 5432, 4854, 4267, 3816, 3579, 3578, 3604, 3884, 4369, 4972,
  5536, 5719, 5247, 4642, 4094, 3721, 3585, 3587, 3723, 4098, 4649, 5261, 5741, 5562, 5000, 4401,
  3922, 3655, 3648, 3652, 3913, 4390, 4993, 5567, 5775, 5305, 4696, 4146, 3775, 3647, 3648, 3800,
  4191, 4756, 5369, 5824, 5549, 4967, 4373, 3921, 3694, 3693, 3744, 4055, 4571, 5189, 5726, 5729,
  5197, 4584, 4073, 3767, 3726, 3729, 3968, 4434, 5039, 5623, 5851, 5379, 4764, 4213, 3849, 3740,
  3742, 3921
]

private def certFarAsymptoticBandUpperSteps : List Nat := [
  4342, 4929, 5537, 5931, 5513, 4906, 4330, 3924, 3768, 3770, 3904, 4293, 4864, 5483, 5933, 5609,
  5011, 4419, 3988, 3802, 3802, 3909, 4277, 4838, 5463, 5936, 5669, 5076, 4477, 4033, 3834, 3834,
  3930, 4293, 4853, 5479, 5957, 5695, 5100, 4500, 4057, 3863, 3863, 3967, 4341, 4908, 5536, 6000,
  5688, 5084, 4488, 4061, 3890, 3891, 4023, 4421, 5005, 5629, 6057, 5640, 5022, 4441, 4046, 3920,
  3922, 4101, 4539, 5145, 5754, 6033, 5555, 4926, 4372, 4025, 3963, 3966, 4209, 4698, 5324, 5901,
  5967, 5425
]

private def certFarAsymptoticBandFinalSteps : List Nat := [
  4796, 4284, 4008, 4007, 4036, 4357, 4902, 5540, 6051, 5846, 5247, 4637, 4191, 4009, 4010, 4143,
  4553, 5151, 5776, 6127, 5664, 5032, 4467, 4113, 4053, 4056, 4310, 4813, 5449, 6014, 5993, 5422,
  4793, 4307, 4076, 4076, 4165, 4545, 5130, 5766, 6198, 5759, 5126, 4549, 4181, 4109, 4112, 4361,
  4866, 5506, 6071, 6026, 5445, 4816, 4340, 4130, 4130, 4247, 4655, 5259, 5889, 6207, 5721, 5079,
  4524, 4201, 4192, 4196, 4508, 5059, 5708, 6216, 5940, 5317, 4712, 4302, 4187, 4190, 4409, 4898,
  5539, 570
]
def certFarAsymptoticBandSteps : List Nat :=
  certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps ++ certFarAsymptoticBandFinalSteps

private theorem certFarAsymptoticBand_entry_valid :
    checkBandChain16D cert16DGlobal 15720970 16290440 certFarAsymptoticBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_initial_valid :
    checkBandChain16D cert16DGlobal 16290440 16903316 certFarAsymptoticBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lower_valid :
    checkBandChain16D cert16DGlobal 16903316 17554370 certFarAsymptoticBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 17554370 18221536 certFarAsymptoticBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_central_valid :
    checkBandChain16D cert16DGlobal 18221536 18930014 certFarAsymptoticBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 18930014 19665180 certFarAsymptoticBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_upper_valid :
    checkBandChain16D cert16DGlobal 19665180 20442934 certFarAsymptoticBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_final_valid :
    checkBandChain16D cert16DGlobal 20442934 21233664 certFarAsymptoticBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certFarAsymptoticBand_valid :
    checkBandChain16D cert16DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 15720970 20442934 21233664
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps) certFarAsymptoticBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 15720970 19665180 20442934
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps) certFarAsymptoticBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 15720970 18930014 19665180
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps) certFarAsymptoticBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 15720970 18221536 18930014
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps) certFarAsymptoticBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 15720970 17554370 18221536
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps) certFarAsymptoticBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 15720970 16903316 17554370
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps) certFarAsymptoticBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 15720970 16290440 16903316
    (certFarAsymptoticBandEntrySteps) certFarAsymptoticBandInitialSteps
    certFarAsymptoticBand_entry_valid certFarAsymptoticBand_initial_valid) certFarAsymptoticBand_lower_valid) certFarAsymptoticBand_lowermid_valid) certFarAsymptoticBand_central_valid) certFarAsymptoticBand_uppermid_valid) certFarAsymptoticBand_upper_valid) certFarAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity16D
