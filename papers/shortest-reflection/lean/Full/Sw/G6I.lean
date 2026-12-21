import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6i_65536 : Probed G6 65536 66048 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_66048 : Probed G6 66048 66560 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_66560 : Probed G6 66560 67072 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_67072 : Probed G6 67072 67584 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_67584 : Probed G6 67584 68096 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_68096 : Probed G6 68096 68608 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_68608 : Probed G6 68608 69120 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_69120 : Probed G6 69120 69632 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_69632 : Probed G6 69632 70144 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_70144 : Probed G6 70144 70656 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_70656 : Probed G6 70656 71168 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_71168 : Probed G6 71168 71680 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_71680 : Probed G6 71680 72192 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_72192 : Probed G6 72192 72704 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_72704 : Probed G6 72704 73216 :=
  chunk (by decide +kernel) (by decide)

theorem g6i_73216 : Probed G6 73216 73728 :=
  chunk (by decide +kernel) (by decide)

theorem g6i : Probed G6 65536 73728 :=
  (((((((((((((((g6i_65536.join g6i_66048).join g6i_66560).join g6i_67072).join g6i_67584).join g6i_68096).join g6i_68608).join g6i_69120).join g6i_69632).join g6i_70144).join g6i_70656).join g6i_71168).join g6i_71680).join g6i_72192).join g6i_72704).join g6i_73216)

end Grid31
