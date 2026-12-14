module

public import TruthMines.TsallisMutualInformation.NearOneCSCheck

/-!
# Core-Only Kernel Certificate (`NearOneCS` Band 6)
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

private theorem certCS_6_0 :
    checkCSTree (csBandPreA ivArith 6) (.sh (.st (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh (.lf 988677 983327) (.lf 988698 983478)))))))) csSub_6_0) csSub_6_1) 0 1 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_6_1 :
    checkCSTree (csBandPreA ivArith 6) (.sh csSub_6_3 (.st (.sh (.st (.sh (.st (.sh (.st (.lf 970829 953103) (.lf 968548 948822)) (.lf 967318 948238)) (.sh (.lf 964993 941988) (.lf 962280 938803))) (.st (.sh (.lf 964877 945466) (.lf 962344 942645)) (.sh (.lf 959455 935591) (.lf 956554 932330)))) (.sh (.st (.sh (.lf 960045 932121) (.lf 956941 928482)) (.sh (.lf 954625 921317) (.lf 951352 917234))) (.st (.sh (.lf 953746 924803) (.lf 950445 921093)) (.sh (.lf 947772 913095) (.lf 944062 908897))))) (.st (.sh (.st (.sh (.lf 959716 939797) (.lf 956982 936897)) (.sh (.lf 953539 929046) (.lf 950397 925703))) (.st (.sh (.lf 954133 933936) (.lf 951148 930904)) (.sh (.lf 947116 922298) (.lf 943687 918811)))) (.sh (.st (.sh (.lf 947026 917350) (.lf 943448 913535)) (.sh (.lf 940209 904676) (.lf 936221 900385))) (.st (.sh (.lf 939729 909657) (.lf 935835 905712)) (.lf 929874 893836))))) (.sh (.st (.sh (.st (.sh (.lf 948710 909604) (.lf 945547 905071)) (.sh (.lf 943058 898718) (.lf 939504 891952))) (.st (.sh (.lf 941535 900421) (.lf 937421 895734)) (.sh (.lf 935093 886782) (.lf 930532 881589)))) (.sh (.st (.sh (.lf 936156 884291) (.lf 933263 877827)) (.sh (.lf 929405 870351) (.lf 926831 862663))) (.st (.sh (.lf 928415 872125) (.lf 923417 866419)) (.lf 918835 853279)))) (.st (.sh (.st (.sh (.lf 933124 891011) (.lf 928680 886260)) (.lf 923373 873748)) (.st (.lf 921631 878969) (.lf 913115 863065))) (.sh (.st (.lf 915573 857790) (.lf 907558 840786)) (.st (.lf 904329 846130) (.lf 895295 828098))))))) 0 1 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_6_2 :
    checkCSTree (csBandPreA ivArith 6) csSub_6_4 1 2 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_6_3 :
    checkCSTree (csBandPreA ivArith 6) csSub_6_5 1 2 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_6_4 :
    checkCSTree (csBandPreA ivArith 6) (.sh csSub_6_6 (.st (.sh (.st (.sh (.st (.sh (.lf 922987 854802) (.lf 920207 846394)) (.sh (.lf 916371 838112) (.lf 912794 828784))) (.st (.lf 911567 836214) (.lf 904093 817980))) (.sh (.st (.lf 906349 816090) (.lf 899211 796650)) (.st (.lf 896484 798547) (.lf 888692 777832)))) (.st (.sh (.st (.lf 899332 822676) (.lf 890922 803387)) (.st (.lf 886077 808981) (.lf 876647 788708))) (.sh (.st (.lf 882334 782895) (.lf 873595 761111)) (.st (.lf 867018 767213) (.lf 862527 756826))))) (.sh (.st (.sh (.st (.lf 891928 775862) (.lf 884514 753589)) (.st (.lf 880772 755715) (.lf 879286 751427))) (.sh (.st (.lf 879810 738877) (.lf 879810 738877)) .pr)) (.st (.sh (.st (.lf 871911 756792) .pr) .pr) .pr)))) 0 1 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_6_5 :
    checkCSTree (csBandPreA ivArith 6) (.sh (.st (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 951791 826386) (.lf 944006 811134)) (.sh (.lf 950299 817576) (.lf 942261 801468))) (.lf 933198 787713)) (.sh (.st (.lf 944469 799437) (.lf 942776 789331)) (.lf 929000 765556))) (.st (.sh (.lf 922081 767876) (.lf 912102 750955)) (.sh (.lf 917251 743972) (.lf 906733 725685)))) (.sh (.st (.sh (.lf 940230 773385) (.lf 924719 741376)) (.sh (.lf 936771 750446) (.lf 920331 714887))) (.st (.sh (.lf 912311 717807) (.lf 901229 698050)) (.sh (.lf 907249 689064) (.lf 895586 667610))))) (.st (.sh (.st (.sh (.lf 902673 735621) (.lf 893492 721382)) (.sh (.lf 896793 709270) (.lf 887140 694054))) (.st (.lf 880698 704595) (.lf 880698 704595))) (.sh (.st (.lf 885695 672161) (.lf 879308 639814)) (.st (.sh (.lf 879929 689518) .pr) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 933198 725384) (.lf 915825 685735)) (.sh (.lf 929569 697921) (.lf 911207 653517))) (.st (.sh (.lf 902037 657304) (.lf 889824 633971)) (.sh (.lf 896716 622024) (.lf 883886 596383)))) (.sh (.st (.sh (.lf 925844 667685) (.lf 906442 617595)) (.sh (.lf 922010 634156) (.lf 901555 577192))) (.st (.sh (.lf 891233 582408) (.lf 877786 553912)) (.sh (.lf 885576 537298) (.lf 871449 505072))))) (.st (.sh (.st (.lf 873116 606032) (.lf 873116 606032)) .pr) (.sh (.st (.sh (.lf 868395 551262) .pr) (.sh (.lf 868395 551262) .pr)) .pr)))) .pr) 0 1 2 31 40 40 = true := by
  decide +kernel

private theorem certCS_6_6 :
    checkCSTree (csBandPreA ivArith 6) (.sh (.st (.sh (.st (.sh (.st (.lf 871521 795012) (.lf 860975 773777)) (.st (.sh (.lf 859586 784313) (.lf 851075 777068)) (.sh (.lf 848111 762379) (.lf 838942 754659)))) (.sh (.st (.lf 851259 753532) .pr) (.st (.sh (.lf 841533 749438) .pr) .pr))) (.st (.sh (.st (.sh (.lf 842022 769664) (.st (.lf 835766 767805) (.lf 835237 766900))) (.sh (.lf 832330 752460) .pr)) .pr) .pr)) .pr) .pr) 1 2 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_6_7 :
    checkCSTree (csBandPreA ivArith 6) .pr 1 2 2 31 40 40 = true := by
  decide +kernel

theorem certCSTree6 : checkCSTree (csBandPreA ivArith 6) nearOneCSTree6 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh (mk_st certCS_6_0 certCS_6_1) (mk_st certCS_6_2 certCS_6_3)) (mk_sh (mk_st certCS_6_4 certCS_6_5) (mk_st certCS_6_6 certCS_6_7)))

end TruthMines.TsallisMutualInformation
end
