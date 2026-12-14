module

public import TruthMines.TsallisMutualInformation.NearOneCSCheck

/-!
# Core-Only Kernel Certificate (`NearOneCS` Band 1)
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit

private theorem mk_sh {bp} {l r : CSTree} {ha hb hd ta tb td : Nat}
    (hl : checkCSTree bp l (ha * 2) (ha + hb) (hd * 2) ta tb td = true)
    (hr : checkCSTree bp r (ha + hb) (hb * 2) (hd * 2) ta tb td = true) :
    checkCSTree bp (.sh l r) ha hb hd ta tb td = true := by
  unfold checkCSTree; rw [hl, hr]; rfl

private theorem mk_st {bp} {l r : CSTree} {ha hb hd ta tb td : Nat}
    (hl : checkCSTree bp l ha hb hd (ta * 2) (ta + tb) (td * 2) = true)
    (hr : checkCSTree bp r ha hb hd (ta + tb) (tb * 2) (td * 2) = true) :
    checkCSTree bp (.st l r) ha hb hd ta tb td = true := by
  unfold checkCSTree; rw [hl, hr]; rfl

private theorem certCS_1_0 :
    checkCSTree (csBandPreA ivArith 1) (.sh (.st (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh (.st .pr (.sh (.lf 988159 985489) (.lf 988141 985516))) (.st .pr (.sh (.lf 987995 985372) (.lf 987762 985111)))))))))) csSub_1_2) (.st (.sh (.st .pr (.sh (.st .pr (.sh (.st (.sh .pr .pr) (.sh (.st (.sh (.lf 988089 985594) (.lf 988072 985619)) (.sh (.lf 987527 984849) (.lf 987291 984586))) (.st (.lf 987759 985278) (.lf 986934 984191)))) (.st (.sh (.st .pr (.lf 988161 985789)) (.st .pr (.lf 987820 985306))) (.sh (.st (.lf 987353 984744) (.lf 986495 983625)) (.st (.lf 986968 984186) (.lf 986090 983022)))))) (.st (.sh .pr (.st .pr (.sh (.st .pr (.sh (.lf 988004 985783) (.lf 987989 985804))) (.st .pr (.lf 987911 985765))))) (.sh (.st (.sh (.st (.sh (.lf 988066 985693) (.lf 988050 985716)) (.lf 987388 984836)) (.st (.lf 987835 985503) (.lf 986949 984360))) (.sh (.st (.lf 986506 983681) (.lf 985597 982482)) (.st (.lf 986036 983171) (.lf 985096 981936)))) (.st (.sh (.st (.lf 987418 985056) (.lf 986503 983879)) (.st (.lf 986995 984602) (.lf 986048 983391))) (.sh (.st (.lf 985558 982655) (.lf 984586 981383)) (.st (.lf 985072 982132) (.lf 984066 980823)))))))) (.st .pr (.sh (.st (.sh (.st .pr (.sh (.st (.lf 988029 985990) (.lf 987510 985339)) (.st (.lf 988000 986029) (.lf 987101 984906)))) (.st (.sh .pr (.st .pr (.lf 987945 986103))) (.sh (.st (.lf 987659 985680) (.lf 986683 984467)) (.lf 986765 984650)))) (.sh (.st (.sh (.st (.lf 986563 984143) (.lf 985585 982897)) (.st (.lf 986123 983676) (.lf 985113 982395))) (.sh (.st (.lf 984576 981602) (.lf 983537 980256)) (.lf 983538 980379))) (.st (.sh (.lf 985156 982551) (.lf 984681 982051)) (.sh (.lf 983005 979814) (.lf 982461 979240))))) (.st (.sh (.st (.sh (.st .pr (.lf 987865 986073)) (.lf 987892 986173)) (.sh (.lf 986346 984213) (.lf 985917 983768))) (.st (.sh (.lf 987613 985903) (.lf 987231 985510)) (.sh (.lf 985479 983315) (.lf 985030 982854)))) (.sh (.st (.sh (.lf 984196 981544) (.lf 983700 981027)) (.sh (.lf 981906 978657) (.lf 981341 978064))) (.st (.sh (.lf 983187 980498) (.lf 982665 979971)) (.sh (.lf 980746 977464) (.lf 980163 976858)))))))) csSub_1_3)) 0 1 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_1_1 :
    checkCSTree (csBandPreA ivArith 1) (.sh (.st csSub_1_5 (.sh csSub_1_6 (.st (.sh (.st (.sh (.st (.sh (.lf 963784 942868) (.lf 961929 940366)) (.sh (.lf 961699 938693) (.lf 959744 936029))) (.st (.sh (.lf 960084 937922) (.lf 958257 935531)) (.sh (.lf 957797 933435) (.lf 955858 930858)))) (.sh (.st (.sh (.lf 959567 934315) (.lf 957495 931497)) (.sh (.lf 957365 929735) (.lf 955212 926758))) (.st (.sh (.lf 955460 928739) (.lf 953418 926001)) (.sh (.lf 953066 923823) (.lf 950914 920938))))) (.st (.sh (.st (.sh (.lf 956426 933144) (.lf 954592 930766)) (.sh (.lf 953934 928326) (.lf 951994 925826))) (.st (.sh (.lf 952747 928432) (.lf 950895 926071)) (.sh (.lf 950055 923322) (.lf 948101 920831)))) (.sh (.st (.sh (.lf 951376 923313) (.lf 949347 920650)) (.sh (.lf 948778 918095) (.lf 946635 915266))) (.st (.sh (.lf 947285 918002) (.lf 945226 915343)) (.sh (.lf 944469 912449) (.lf 942296 909651)))))) (.sh (.st (.sh (.st (.sh (.lf 955160 924986) (.lf 952869 921818)) (.sh (.lf 952873 920010) (.lf 950496 916676))) (.st (.sh (.lf 950616 918719) (.lf 948372 915657)) (.sh (.lf 948134 913387) (.lf 945765 910154)))) (.sh (.st (.sh (.lf 950573 914843) (.lf 948067 911289)) (.sh (.lf 948234 909447) (.lf 945615 905700))) (.st (.sh (.lf 945599 907836) (.lf 943129 904437)) (.sh (.lf 943025 902047) (.lf 940440 898464))))) (.st (.sh (.st (.sh (.lf 946115 912635) (.lf 943869 909648)) (.sh (.lf 943422 906958) (.lf 941067 903805))) (.st (.sh (.lf 941601 906680) (.lf 939339 903721)) (.sh (.lf 938681 900681) (.lf 936296 897551)))) (.sh (.st (.sh (.lf 940670 901065) (.lf 938210 897734)) (.sh (.lf 937866 894921) (.lf 935299 891437))) (.st (.sh (.lf 935728 894439) (.lf 933231 891149)) (.lf 931398 886234)))))))) csSub_1_7) 0 1 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_1_2 :
    checkCSTree (csBandPreA ivArith 1) (.sh csSub_1_9 (.st csSub_1_10 (.sh (.st (.sh (.st (.sh (.st (.lf 962139 958615) (.lf 957416 953206)) (.st (.lf 959791 956493) (.lf 954781 950826))) (.sh (.st (.lf 952456 947465) (.lf 947264 941422)) (.lf 946772 941728))) (.st (.sh (.st (.lf 957289 954266) (.lf 951942 948330)) (.st (.lf 954575 951900) (.lf 948890 945680))) (.sh (.lf 943438 938813) (.lf 939857 935761)))) (.sh (.st (.sh (.lf 939086 931797) (.lf 935291 928481)) (.sh (.lf 927447 917889) (.lf 922944 914017))) (.st (.sh (.lf 931244 924997) (.lf 926878 921349)) (.sh (.lf 918097 909928) (.lf 912884 905651))))) (.st (.sh (.st (.sh (.st (.lf 951653 949395) (.lf 945618 942909)) (.st (.lf 948510 946746) (.lf 942042 939952))) (.sh (.st (.lf 939262 936069) (.lf 932633 928885)) (.st (.lf 935297 932805) (.lf 928225 925319)))) (.st (.sh (.st (.lf 945071 943936) (.lf 938212 936830)) (.st (.lf 941362 940940) (.lf 934003 933508))) (.sh (.st (.lf 930985 929378) (.lf 923433 921551)) (.st (.lf 926305 925717) (.lf 918234 917560))))) (.sh (.st (.sh (.lf 922159 917491) (.lf 917057 913455)) (.sh (.lf 907276 901190) (.lf 901200 896486))) (.st (.sh (.lf 911530 909181) (.lf 905508 904656)) (.sh (.lf 894592 891517) (.lf 887412 886303)))))))) 1 2 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_1_3 :
    checkCSTree (csBandPreA ivArith 1) csSub_1_11 1 2 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_1_4 :
    checkCSTree (csBandPreA ivArith 1) (.sh (.st csSub_1_12 csSub_1_13) (.st (.sh (.st (.sh (.st (.sh (.st (.lf 922808 872196) (.lf 919404 864774)) (.st (.lf 917208 865061) (.lf 913577 857300))) (.sh (.st (.lf 915958 857079) (.lf 912484 849103)) (.st (.lf 909905 849264) (.lf 906180 840915)))) (.st (.sh (.lf 909553 853924) (.lf 904474 846127)) (.sh (.lf 901730 837174) (.lf 896266 828714)))) (.sh (.st (.sh (.st (.lf 908949 840827) (.lf 905352 832239)) (.st (.lf 902413 832305) (.lf 898594 823370))) (.sh (.st (.lf 901735 823362) (.lf 898075 814143)) (.lf 892803 809403))) (.st (.sh (.lf 893721 819252) (.lf 887862 810104)) (.sh (.lf 885520 800083) (.lf 879251 790223))))) (.st (.sh (.st (.sh (.lf 898290 838868) (.lf 891858 831545)) (.sh (.lf 889583 820841) (.lf 882649 812918))) (.st (.sh (.lf 885151 824155) (.lf 878167 816682)) (.sh (.lf 875421 804929) (.lf 867866 796861)))) (.sh (.st (.sh (.lf 880667 801604) (.lf 873210 793064)) (.sh (.lf 871590 781091) (.lf 863719 772174))) (.st (.sh (.lf 865464 784496) (.lf 857360 775848)) (.sh (.st (.lf 859129 771056) .pr) .pr))))) (.sh (.st (.sh (.st (.sh (.st (.lf 894358 804609) (.lf 890617 794700)) (.lf 884904 789562)) (.sh (.st (.lf 886833 784460) (.lf 882992 773801)) (.lf 876850 768301))) (.st (.sh (.lf 877156 779575) (.lf 870345 771746)) (.sh (.st (.lf 872957 768877) .pr) .pr))) (.sh (.st (.sh (.lf 877187 757087) (.st (.lf 875170 763689) .pr)) (.sh (.st (.lf 876502 755052) .pr) .pr)) .pr)) (.st (.sh (.st (.sh (.st (.lf 867793 772274) .pr) .pr) .pr) .pr) .pr)))) 0 1 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_1_5 :
    checkCSTree (csBandPreA ivArith 1) (.sh csSub_1_14 .pr) 0 1 2 31 40 40 = true := by
  decide +kernel

private theorem certCS_1_6 :
    checkCSTree (csBandPreA ivArith 1) (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 870824 809091) (.lf 863142 801394)) (.sh (.lf 859970 788719) (.lf 851660 780465))) (.st (.sh (.lf 855043 793584) (.lf 846492 785613)) (.sh (.lf 842936 772085) (.st (.lf 836913 769183) (.lf 830458 757886))))) (.sh (.st (.sh (.lf 848872 767134) (.st (.lf 842904 763961) .pr)) .pr) (.st (.sh (.st (.lf 835956 759394) .pr) .pr) .pr))) (.st (.sh (.st (.sh (.st (.lf 840758 782955) (.lf 834078 771954)) (.st (.lf 831336 774811) (.sh (.lf 829967 770785) .pr))) (.sh (.st (.lf 827325 760657) (.sh (.lf 826234 756762) .pr)) .pr)) .pr) .pr)) .pr) .pr) 1 2 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_1_7 :
    checkCSTree (csBandPreA ivArith 1) .pr 1 2 2 31 40 40 = true := by
  decide +kernel

theorem certCSTree1 : checkCSTree (csBandPreA ivArith 1) nearOneCSTree1 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh (mk_st certCS_1_0 certCS_1_1) (mk_st certCS_1_2 certCS_1_3)) (mk_sh (mk_st certCS_1_4 certCS_1_5) (mk_st certCS_1_6 certCS_1_7)))

end TruthMines.TsallisMutualInformation
end
