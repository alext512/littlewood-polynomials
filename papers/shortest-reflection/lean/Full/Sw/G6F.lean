import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6f_40960 : Probed G6 40960 41472 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_41472 : Probed G6 41472 41984 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_41984 : Probed G6 41984 42496 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_42496 : Probed G6 42496 43008 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_43008 : Probed G6 43008 43520 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_43520 : Probed G6 43520 44032 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_44032 : Probed G6 44032 44544 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_44544 : Probed G6 44544 45056 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_45056 : Probed G6 45056 45568 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_45568 : Probed G6 45568 46080 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_46080 : Probed G6 46080 46592 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_46592 : Probed G6 46592 47104 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_47104 : Probed G6 47104 47616 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_47616 : Probed G6 47616 48128 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_48128 : Probed G6 48128 48640 :=
  chunk (by decide +kernel) (by decide)

theorem g6f_48640 : Probed G6 48640 49152 :=
  chunk (by decide +kernel) (by decide)

theorem g6f : Probed G6 40960 49152 :=
  (((((((((((((((g6f_40960.join g6f_41472).join g6f_41984).join g6f_42496).join g6f_43008).join g6f_43520).join g6f_44032).join g6f_44544).join g6f_45056).join g6f_45568).join g6f_46080).join g6f_46592).join g6f_47104).join g6f_47616).join g6f_48128).join g6f_48640)

end Grid31
