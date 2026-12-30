import WhitneyLean
import WhitneyWork.SendovManual
import WhitneyWork.SendovShort0
import WhitneyWork.SendovShort1

-- Adjacent endpoints must agree definitionally.
namespace Whitney.Sendov

theorem Short_cover : Covered 0 2 12857 10000 :=
  Covered.join
    (Covered.join
      (Covered.join
        (Covered.join
          (Covered.join
            (Covered.join
              (Covered.join
                (Short_2600.cover (by decide))
                (Short_2250.cover (by decide)))
              (Covered.join
                (Short_1900.cover (by decide))
                (Short_1640.cover (by decide))))
            (Covered.join
              (Covered.join
                (Short_1450.cover (by decide))
                (Short_1300.cover (by decide)))
              (Covered.join
                (Short_1180.cover (by decide))
                (Covered.join
                  (Short_1080.cover (by decide))
                  (Short_996.cover (by decide))))))
          (Covered.join
            (Covered.join
              (Covered.join
                (Short_924.cover (by decide))
                (Short_862.cover (by decide)))
              (Covered.join
                (Short_806.cover (by decide))
                (Covered.join
                  (Short_756.cover (by decide))
                  (Short_710.cover (by decide)))))
            (Covered.join
              (Covered.join
                (Short_689.cover (by decide))
                (Short_669.cover (by decide)))
              (Covered.join
                (Short_632.cover (by decide))
                (Covered.join
                  (Short_615.cover (by decide))
                  (Short_598.cover (by decide)))))))
        (Covered.join
          (Covered.join
            (Covered.join
              (Covered.join
                (Short_566.cover (by decide))
                (Short_536.cover (by decide)))
              (Covered.join
                (Short_522.cover (by decide))
                (Short_515.cover (by decide))))
            (Covered.join
              (Covered.join
                (Short_508.cover (by decide))
                (Short_482.cover (by decide)))
              (Covered.join
                (Short_458.cover (by decide))
                (Covered.join
                  (Short_435.cover (by decide))
                  (Short_414.cover (by decide))))))
          (Covered.join
            (Covered.join
              (Covered.join
                (Short_394.cover (by decide))
                (Short_375.cover (by decide)))
              (Covered.join
                (Short_357.cover (by decide))
                (Covered.join
                  (Short_348.cover (by decide))
                  (Short_340.cover (by decide)))))
            (Covered.join
              (Covered.join
                (Short_324.cover (by decide))
                (Short_308.cover (by decide)))
              (Covered.join
                (Short_294.cover (by decide))
                (Covered.join
                  (Short_288.cover (by decide))
                  (Short_280.cover (by decide))))))))
      (Covered.join
        (Covered.join
          (Covered.join
            (Covered.join
              (Covered.join
                (Short_266.cover (by decide))
                (Short_260.cover (by decide)))
              (Covered.join
                (Short_254.cover (by decide))
                (Short_242.cover (by decide))))
            (Covered.join
              (Covered.join
                (Short_231.cover (by decide))
                (Short_220.cover (by decide)))
              (Covered.join
                (Short_210.cover (by decide))
                (Covered.join
                  (Short_200.cover (by decide))
                  (Short_190.cover (by decide))))))
          (Covered.join
            (Covered.join
              (Covered.join
                (Short_180.cover (by decide))
                (Short_171.cover (by decide)))
              (Covered.join
                (Short_168.cover (by decide))
                (Covered.join
                  (Short_162.cover (by decide))
                  (Short_153.cover (by decide)))))
            (Covered.join
              (Covered.join
                (Short_144.cover (by decide))
                (Short_136.cover (by decide)))
              (Covered.join
                (Short_128.cover (by decide))
                (Covered.join
                  (Short_120.cover (by decide))
                  (Short_112.cover (by decide)))))))
        (Covered.join
          (Covered.join
            (Covered.join
              (Covered.join
                (Short_104.cover (by decide))
                (Short_96.cover (by decide)))
              (Covered.join
                (Short_88.cover (by decide))
                (Covered.join
                  (Short_80.cover (by decide))
                  (Short_72.cover (by decide)))))
            (Covered.join
              (Covered.join
                (Short_66.cover (by decide))
                (Short_60.cover (by decide)))
              (Covered.join
                (Short_54.cover (by decide))
                (Covered.join
                  (Short_48.cover (by decide))
                  (Short_42.cover (by decide))))))
          (Covered.join
            (Covered.join
              (Covered.join
                (Short_36.cover (by decide))
                (Short_32.cover (by decide)))
              (Covered.join
                (Short_28.cover (by decide))
                (Covered.join
                  (Short_24.cover (by decide))
                  (Short_21.cover (by decide)))))
            (Covered.join
              (Covered.join
                (Short_18.cover (by decide))
                (Short_15.cover (by decide)))
              (Covered.join
                (Short_12.cover (by decide))
                (Covered.join
                  (Short_10.cover (by decide))
                  (Short_8.cover (by decide)))))))))
    (manual_cover.weaken (by norm_num))

end Whitney.Sendov
